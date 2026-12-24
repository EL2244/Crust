-- Written by code/translate.sh from the crate serac. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Serac.Types
import Rust.Serac.Models
import Rust.Serac.Ext
import Rust.Serac.Funs.Profile
import Rust.Serac.Funs.Rule
import Rust.Serac.Funs.View
import Rust.Serac.Funs.ZeroizeSrcLib
import Rust.Std.Extra.FlattenedMut
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace serac

variable [X : Ext]

/-- [serac::sign::first]:
    Source: 'serac/src/sign.rs' -/
def _root_.serac.sign.first
  (limits : view.Limits) (batch : Array Std.U8 64#usize) (k : Std.Usize)
  (message : Array Std.U8 64#usize) :
  Result (Array Std.U8 64#usize)
  := do
  let s ← lift (Array.to_slice batch)
  let i ← lift (UScalar.cast .U8 k)
  let s1 ← lift (Array.to_slice (Array.make 1#usize [ i ]))
  let i1 ← rule.MESSAGE
  let b ← view.Limits.holds limits i1
  let s2 ←
    if b
    then ok (Array.to_slice message)
    else let a := Array.repeat 64#usize 0#u8
         ok (Array.to_slice a)
  let s3 ← lift (Array.to_slice (Array.make 3#usize [ s, s1, s2 ]))
  seed_engine.hash.digest (Rust.toStr "serac/view") s3

/-- [serac::sign::named]:
    Source: 'serac/src/sign.rs' -/
def _root_.serac.sign.named
  (limits : view.Limits) (d : Array Std.U8 64#usize) (kit : order.Name) :
  Result (Array Std.U8 64#usize)
  := do
  let i ← lift (UScalar.cast .U16 kit.index)
  let index ← lift (core.num.U16.to_le_bytes i)
  let i1 ← rule.KIT_NAME
  let b ← view.Limits.holds limits i1
  if b
  then
    let s ← lift (Array.to_slice d)
    let s1 ← lift (Array.to_slice kit.batch)
    let s2 ← lift (Array.to_slice index)
    let s3 ← lift (Array.to_slice (Array.make 3#usize [ s, s1, s2 ]))
    seed_engine.hash.digest (Rust.toStr "serac/kit") s3
  else ok d

/-- [serac::sign::next]:
    Source: 'serac/src/sign.rs' -/
def _root_.serac.sign.next
  (limits : view.Limits) (d : Array Std.U8 64#usize) (reply : Slice Std.U8) :
  Result (Array Std.U8 64#usize)
  := do
  let s ← lift (Array.to_slice d)
  let i := Slice.len reply
  let i1 ← rule.VIEW
  let b ← view.Limits.holds limits i1
  let i2 ← if b
           then ok 0#usize
           else ok 7#usize
  let i3 ← i - i2
  let s1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.U8) reply { «end» := i3 }
  let s2 ← lift (Array.to_slice (Array.make 2#usize [ s, s1 ]))
  seed_engine.hash.digest (Rust.toStr "serac/reply") s2

/-- [serac::sign::pad]: loop body 0:
    Source: 'serac/src/sign.rs' -/
@[rust_loop_body]
def _root_.serac.sign.pad_loop0.body
  (pad : alloc.vec.Vec Std.U32) (iter : core.ops.range.Range Std.Usize)
  (values : Slice Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U32))
    (Slice Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done values)
  | some l =>
    let i ← Slice.index_usize values l
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) pad l
    let i2 ← mldsa.ring.add i i1
    let s ← Slice.update values l i2
    ok (cont (iter1, s))

/-- [serac::sign::pad]: loop 0:
    Source: 'serac/src/sign.rs' -/
@[rust_loop]
def _root_.serac.sign.pad_loop0
  (iter : core.ops.range.Range Std.Usize) (values : Slice Std.U32)
  (pad : alloc.vec.Vec Std.U32) :
  Result (Slice Std.U32)
  := do
  loop
    (fun (iter1, values1) => sign.pad_loop0.body pad iter1 values1)
    (iter, values)

/-- [serac::sign::pad]: loop body 1:
    Source: 'serac/src/sign.rs' -/
@[rust_loop_body]
def _root_.serac.sign.pad_loop1.body
  (pad : alloc.vec.Vec Std.U32) (iter : core.ops.range.Range Std.Usize)
  (values : Slice Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U32))
    (Slice Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done values)
  | some l =>
    let i ← Slice.index_usize values l
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) pad l
    let i2 ← mldsa.ring.sub i i1
    let s ← Slice.update values l i2
    ok (cont (iter1, s))

/-- [serac::sign::pad]: loop 1:
    Source: 'serac/src/sign.rs' -/
@[rust_loop]
def _root_.serac.sign.pad_loop1
  (iter : core.ops.range.Range Std.Usize) (values : Slice Std.U32)
  (pad : alloc.vec.Vec Std.U32) :
  Result (Slice Std.U32)
  := do
  loop
    (fun (iter1, values1) => sign.pad_loop1.body pad iter1 values1)
    (iter, values)

/-- [serac::sign::pad]:
    Source: 'serac/src/sign.rs' -/
def _root_.serac.sign.pad
  (values : Slice Std.U32) (s : mldsa.keccak.Stream) (add : Bool) :
  Result ((Slice Std.U32) × mldsa.keccak.Stream)
  := do
  let i := Slice.len values
  let pad ← alloc.vec.from_elem core.clone.CloneU32 0#u32 i
  let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut pad)
  let (s2, s3) ← seed_engine.hash.residues s s1
  if add
  then
    let pad1 := deref_mut_back s3
    let i1 := alloc.vec.Vec.len pad1
    let values1 ← sign.pad_loop0 { start := 0#usize, «end» := i1 } values pad1
    let _ ←
      alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes) pad1
    ok (values1, s2)
  else
    let pad1 := deref_mut_back s3
    let i1 := alloc.vec.Vec.len pad1
    let values1 ← sign.pad_loop1 { start := 0#usize, «end» := i1 } values pad1
    let _ ←
      alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes) pad1
    ok (values1, s2)

/-- [serac::sign::layer]: loop body 0:
    Source: 'serac/src/sign.rs' -/
@[rust_loop_body]
def _root_.serac.sign.layer_loop.body
  (i : Std.Usize) (i1 : Std.Usize) (a : Array Std.U8 64#usize)
  (l : seed_engine.keys.Long) (i2 : Std.Usize) (i3 : Std.Usize)
  (a1 : Array Std.U8 64#usize) (v : alloc.vec.Vec (Array Std.U8 32#usize))
  (v1 : alloc.vec.Vec Std.U32) (v2 : alloc.vec.Vec (Array Std.U8 32#usize))
  (v3 : alloc.vec.Vec Std.U32) (v4 : alloc.vec.Vec (Array Std.U8 32#usize))
  (t : seed_engine.keys.Tag) (o : seed_engine.keys.Origin)
  (a2 : Array Std.U8 64#usize) (o1 : Option seed_engine.sealed.Hedge)
  (kid : Array Std.U8 64#usize) (iter : core.ops.range.Range Std.Usize)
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
      let s ← lift (Array.to_slice kid)
      let s1 ← lift (Array.to_slice (Array.make 1#usize [ s ]))
      let (a3, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
          Std.U8 32#usize)) out l1
      let (s2, to_slice_mut_back) ← lift (Array.to_slice_mut a3)
      let s3 ←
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
          } l1 (Rust.toStr "serac/layer") s1 s2
      let a4 := to_slice_mut_back s3
      let out1 := index_mut_back a4
      ok (cont (iter1, out1))
    else ok (cont (iter1, out))

/-- [serac::sign::layer]: loop 0:
    Source: 'serac/src/sign.rs' -/
@[rust_loop]
def _root_.serac.sign.layer_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (a : Array Std.U8 64#usize) (l : seed_engine.keys.Long) (i2 : Std.Usize)
  (i3 : Std.Usize) (a1 : Array Std.U8 64#usize)
  (v : alloc.vec.Vec (Array Std.U8 32#usize)) (v1 : alloc.vec.Vec Std.U32)
  (v2 : alloc.vec.Vec (Array Std.U8 32#usize)) (v3 : alloc.vec.Vec Std.U32)
  (v4 : alloc.vec.Vec (Array Std.U8 32#usize)) (t : seed_engine.keys.Tag)
  (o : seed_engine.keys.Origin) (a2 : Array Std.U8 64#usize)
  (o1 : Option seed_engine.sealed.Hedge) (kid : Array Std.U8 64#usize)
  (out : alloc.vec.Vec (Array Std.U8 32#usize)) :
  Result (alloc.vec.Vec (Array Std.U8 32#usize))
  := do
  loop
    (fun (iter1, out1) => sign.layer_loop.body i i1 a l i2 i3 a1 v v1 v2 v3 v4
      t o a2 o1 kid iter1 out1)
    (iter, out)

/-- [serac::sign::layer]:
    Source: 'serac/src/sign.rs' -/
def _root_.serac.sign.layer
  (keys : seed_engine.keys.Keys) (kid : Array Std.U8 64#usize) :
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
    keys.salt keys.seal kid out

/-- [serac::sign::{serac::sign::Step}::pads]:
    Source: 'serac/src/sign.rs' -/
def _root_.serac.sign.Step.pads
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

/-- [serac::sign::{serac::sign::Step}::others]:
    Source: 'serac/src/sign.rs' -/
def _root_.serac.sign.Step.others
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

/-- [serac::sign::{serac::sign::Step}::terms]: loop body 0:
    Source: 'serac/src/sign.rs' -/
@[rust_loop_body]
def _root_.serac.sign.Step.terms_loop.body
  (self : sign.Step) (g : key.Group) (i : Std.Usize)
  (a : Array Std.U8 32#usize) (v : alloc.vec.Vec (Array Std.U32 256#usize))
  (v1 : alloc.vec.Vec (Array Std.U32 256#usize))
  (v2 : alloc.vec.Vec (alloc.vec.Vec Std.U64)) (v3 : alloc.vec.Vec Std.U64)
  (p : ((alloc.vec.Vec seed_engine.fq.F) × (alloc.vec.Vec seed_engine.k.K)))
  (p1 : ((alloc.vec.Vec seed_engine.fq.F) × (alloc.vec.Vec seed_engine.k.K)))
  (v4 : alloc.vec.Vec seed_engine.fq.F) (o : seed_engine.keys.Origin)
  (a1 : Array Std.U8 64#usize) (layer : Slice (Array Std.U8 32#usize))
  (v5 : Std.Usize) (others : alloc.vec.Vec Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (x : seed_engine.fq.F)
  (y : seed_engine.k.K) :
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
          own := a,
          s1 := v,
          s2 := v1,
          ring := v2,
          gamma := v3,
          tag := p,
          tags := p1,
          sigmas := v4,
          origin := o,
          keys := a1
        } layer i1 (Rust.toStr "serac/tag") v5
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

/-- [serac::sign::{serac::sign::Step}::terms]: loop 0:
    Source: 'serac/src/sign.rs' -/
@[rust_loop]
def _root_.serac.sign.Step.terms_loop
  (iter : core.ops.range.Range Std.Usize) (self : sign.Step) (g : key.Group)
  (i : Std.Usize) (a : Array Std.U8 32#usize)
  (v : alloc.vec.Vec (Array Std.U32 256#usize))
  (v1 : alloc.vec.Vec (Array Std.U32 256#usize))
  (v2 : alloc.vec.Vec (alloc.vec.Vec Std.U64)) (v3 : alloc.vec.Vec Std.U64)
  (p : ((alloc.vec.Vec seed_engine.fq.F) × (alloc.vec.Vec seed_engine.k.K)))
  (p1 : ((alloc.vec.Vec seed_engine.fq.F) × (alloc.vec.Vec seed_engine.k.K)))
  (v4 : alloc.vec.Vec seed_engine.fq.F) (o : seed_engine.keys.Origin)
  (a1 : Array Std.U8 64#usize) (layer : Slice (Array Std.U8 32#usize))
  (v5 : Std.Usize) (others : alloc.vec.Vec Std.Usize) (x : seed_engine.fq.F)
  (y : seed_engine.k.K) :
  Result (seed_engine.fq.F × seed_engine.k.K)
  := do
  loop
    (fun (iter1, x1, y1) => sign.Step.terms_loop.body self g i a v v1 v2 v3 p
      p1 v4 o a1 layer v5 others iter1 x1 y1)
    (iter, x, y)

/-- [serac::sign::{serac::sign::Step}::terms]:
    Source: 'serac/src/sign.rs' -/
def _root_.serac.sign.Step.terms
  (self : sign.Step) (share : key.Share)
  (layer : Slice (Array Std.U8 32#usize)) (limits : view.Limits)
  (c_hat : Array Std.U32 256#usize) (attempt : attempts.Attempt)
  (i : Std.Usize) (v : Std.Usize) (weight : (Std.U32 × seed_engine.k.K)) :
  Result (seed_engine.fq.F × seed_engine.k.K)
  := do
  let others ← sign.Step.others self share.me limits
  let sum ← seed_engine.fq.Sum.Insts.CoreDefaultDefault.default
  let i1 ← nunatak_cores.key.SLOTS * v
  let s ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
      seed_engine.fq.F) share.sigmas { start := i1 }
  let s1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      seed_engine.fq.F) s { «end» := nunatak_cores.key.SLOTS }
  let s2 ← lift (Array.to_slice c_hat)
  let sum1 ← seed_engine.fq.Sum.add_scaled sum s1 s2
  let (f, _) ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      (seed_engine.fq.F × seed_engine.k.K)) attempt.zeta i
  let f1 ← seed_engine.fq.Sum.reduce sum1
  let f2 ← seed_engine.fq.F.plus f f1
  let (i2, k) := weight
  let x ← seed_engine.fq.F.scale f2 i2
  let (_, k1) ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      (seed_engine.fq.F × seed_engine.k.K)) attempt.zeta i
  let y ← seed_engine.k.K.times k1 k
  let i3 := alloc.vec.Vec.len others
  let (x1, y1) ←
    sign.Step.terms_loop { start := 0#usize, «end» := i3 } self share.group
      share.me share.own share.s1 share.s2 share.ring share.gamma share.tag
      share.tags share.sigmas share.origin share.keys layer v others x y
  let _ ←
    zeroize.Zeroize.Blanket.zeroize
      seed_engine.fq.Sum.Insts.ZeroizeDefaultIsZeroes sum1
  ok (x1, y1)

/-- [serac::sign::transform]:
    Source: 'serac/src/sign.rs' -/
def _root_.serac.sign.transform
  (c : Array Std.U32 256#usize) : Result (Array Std.U32 256#usize) := do
  mldsa.ring.ntt c

/-- [serac::sign::{serac::sign::Step}::tags]: loop body 0:
    Source: 'serac/src/sign.rs' -/
@[rust_loop_body]
def _root_.serac.sign.Step.tags_loop.body
  (share : key.Share) (i : Std.U32) (a : Array Std.U8 64#usize)
  (k : profile.Kind) (i1 : Std.Usize) (i2 : Std.Usize)
  (p : nunatak_cores.profile.Profile) (b : Bool) (a1 : Array Std.U8 64#usize)
  (a2 : Array Std.U8 64#usize) (a3 : Array Std.U8 64#usize)
  (v : alloc.vec.Vec Std.U8) (a4 : Array (Array Std.U32 256#usize) 6#usize)
  (m : mldsa.ring.Matrix) (a5 : Array Std.U8 64#usize) (me : Std.Usize)
  (a6 : Array Std.U8 32#usize) (v1 : alloc.vec.Vec (Array Std.U32 256#usize))
  (v2 : alloc.vec.Vec (Array Std.U32 256#usize))
  (v3 : alloc.vec.Vec (alloc.vec.Vec Std.U64)) (v4 : alloc.vec.Vec Std.U64)
  (p1 : ((alloc.vec.Vec seed_engine.fq.F) × (alloc.vec.Vec seed_engine.k.K)))
  (p2 : ((alloc.vec.Vec seed_engine.fq.F) × (alloc.vec.Vec seed_engine.k.K)))
  (v5 : alloc.vec.Vec seed_engine.fq.F) (o : seed_engine.keys.Origin)
  (a7 : Array Std.U8 64#usize) (layer : Slice (Array Std.U8 32#usize))
  (limits : view.Limits) (c_hat : Array Std.U32 256#usize) (i3 : Std.U32)
  (k1 : seed_engine.k.K) (signers : alloc.vec.Vec Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (attempt : attempts.Attempt)
  (out : alloc.vec.Vec Std.U8) (f : seed_engine.fq.F) (k2 : seed_engine.k.K) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × attempts.Attempt ×
    (alloc.vec.Vec Std.U8) × seed_engine.fq.F × seed_engine.k.K)
    ((alloc.vec.Vec Std.U8) × seed_engine.fq.F × seed_engine.k.K))
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none => ok (done (out, f, k2))
  | some i4 =>
    let i5 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        signers i4
    let (x, y) ←
      sign.Step.terms { signers := i, d := a }
        {
          group :=
            {
              profile :=
                { kind := k, t := i1, scale := i2, cores := p, sealed := b },
              holders := a1,
              setup := a2,
              kid := a3,
              pk := v,
              t := a4,
              a := m,
              tr := a5
            },
          me,
          own := a6,
          s1 := v1,
          s2 := v2,
          ring := v3,
          gamma := v4,
          tag := p1,
          tags := p2,
          sigmas := v5,
          origin := o,
          keys := a7
        } layer limits c_hat attempt i4 i5 (i3, k1)
    let i6 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        signers i4
    let (attempt1, out1, f1, k3) ←
      if i6 = share.me
      then
        do
        let (f2, k4) := attempt.shown
        let f3 ← seed_engine.fq.F.plus x f2
        let k5 ← seed_engine.k.K.plus y k4
        ok (attempt, out, f3, k5)
      else
        do
        let f2 ← ct.open seed_engine.fq.F.Insts.CoreMarkerCopy x
        let out2 ← seed_engine.wire.put_f out f2
        let k4 ← ct.open seed_engine.k.K.Insts.CoreMarkerCopy y
        let out3 ← seed_engine.k.K.encode k4 out2
        ok (attempt, out3, f, k2)
    let _ ←
      zeroize.Zeroize.Blanket.zeroize
        seed_engine.fq.F.Insts.ZeroizeDefaultIsZeroes x
    let _ ←
      zeroize.Zeroize.Blanket.zeroize
        seed_engine.k.K.Insts.ZeroizeDefaultIsZeroes y
    ok (cont (iter1, attempt1, out1, f1, k3))

/-- [serac::sign::{serac::sign::Step}::tags]: loop 0:
    Source: 'serac/src/sign.rs' -/
@[rust_loop]
def _root_.serac.sign.Step.tags_loop
  (share : key.Share) (iter : core.ops.range.Range Std.Usize) (i : Std.U32)
  (a : Array Std.U8 64#usize) (k : profile.Kind) (i1 : Std.Usize)
  (i2 : Std.Usize) (p : nunatak_cores.profile.Profile) (b : Bool)
  (a1 : Array Std.U8 64#usize) (a2 : Array Std.U8 64#usize)
  (a3 : Array Std.U8 64#usize) (v : alloc.vec.Vec Std.U8)
  (a4 : Array (Array Std.U32 256#usize) 6#usize) (m : mldsa.ring.Matrix)
  (a5 : Array Std.U8 64#usize) (me : Std.Usize) (a6 : Array Std.U8 32#usize)
  (v1 : alloc.vec.Vec (Array Std.U32 256#usize))
  (v2 : alloc.vec.Vec (Array Std.U32 256#usize))
  (v3 : alloc.vec.Vec (alloc.vec.Vec Std.U64)) (v4 : alloc.vec.Vec Std.U64)
  (p1 : ((alloc.vec.Vec seed_engine.fq.F) × (alloc.vec.Vec seed_engine.k.K)))
  (p2 : ((alloc.vec.Vec seed_engine.fq.F) × (alloc.vec.Vec seed_engine.k.K)))
  (v5 : alloc.vec.Vec seed_engine.fq.F) (o : seed_engine.keys.Origin)
  (a7 : Array Std.U8 64#usize) (layer : Slice (Array Std.U8 32#usize))
  (limits : view.Limits) (attempt : attempts.Attempt)
  (out : alloc.vec.Vec Std.U8) (c_hat : Array Std.U32 256#usize) (i3 : Std.U32)
  (k1 : seed_engine.k.K) (signers : alloc.vec.Vec Std.Usize)
  (f : seed_engine.fq.F) (k2 : seed_engine.k.K) :
  Result ((alloc.vec.Vec Std.U8) × seed_engine.fq.F × seed_engine.k.K)
  := do
  loop
    (fun (iter1, attempt1, out1, f1, k3) => sign.Step.tags_loop.body share i a
      k i1 i2 p b a1 a2 a3 v a4 m a5 me a6 v1 v2 v3 v4 p1 p2 v5 o a7 layer
      limits c_hat i3 k1 signers iter1 attempt1 out1 f1 k3)
    (iter, attempt, out, f, k2)

/-- [serac::sign::{serac::sign::Step}::tags]:
    Source: 'serac/src/sign.rs' -/
def _root_.serac.sign.Step.tags
  (self : sign.Step) (share : key.Share)
  (layer : Slice (Array Std.U8 32#usize)) (limits : view.Limits)
  (view1 : view.View) (attempt : attempts.Attempt) (out : alloc.vec.Vec Std.U8)
  :
  Result ((seed_engine.fq.F × seed_engine.k.K) × (alloc.vec.Vec Std.U8))
  := do
  let c_hat ← sign.transform view1.c
  let e ← nunatak_cores.profile.Profile.small share.group.profile.cores
  let i ← seed_engine.fq.lagrange self.signers share.me
  let i1 ← seed_engine.small.Small.lagrange e self.signers share.me
  let k ← seed_engine.k.K.embed e i1
  let signers ← seed_engine.program.members self.signers
  let i2 := alloc.vec.Vec.len signers
  let (out1, f, k1) ←
    sign.Step.tags_loop share { start := 0#usize, «end» := i2 } self.signers
      self.d share.group.profile.kind share.group.profile.t
      share.group.profile.scale share.group.profile.cores
      share.group.profile.sealed share.group.holders share.group.setup
      share.group.kid share.group.pk share.group.t share.group.a share.group.tr
      share.me share.own share.s1 share.s2 share.ring share.gamma share.tag
      share.tags share.sigmas share.origin share.keys layer limits attempt out
      c_hat i k signers seed_engine.fq.F.ZERO seed_engine.k.K.ZERO
  ok ((f, k1), out1)

/-- [serac::sign::{serac::sign::Step}::mask]: loop body 0:
    Source: 'serac/src/sign.rs' -/
@[rust_loop_body]
def _root_.serac.sign.Step.mask_loop.body
  (share : key.Share) (i : Std.U32) (a : Array Std.U8 64#usize) (g : key.Group)
  (me : Std.Usize) (a1 : Array Std.U8 32#usize)
  (v : alloc.vec.Vec (Array Std.U32 256#usize))
  (v1 : alloc.vec.Vec (Array Std.U32 256#usize))
  (v2 : alloc.vec.Vec (alloc.vec.Vec Std.U64)) (v3 : alloc.vec.Vec Std.U64)
  (p : ((alloc.vec.Vec seed_engine.fq.F) × (alloc.vec.Vec seed_engine.k.K)))
  (p1 : ((alloc.vec.Vec seed_engine.fq.F) × (alloc.vec.Vec seed_engine.k.K)))
  (v4 : alloc.vec.Vec seed_engine.fq.F) (o : seed_engine.keys.Origin)
  (a2 : Array Std.U8 64#usize) (layer : Slice (Array Std.U8 32#usize))
  (others : alloc.vec.Vec Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (x : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64) Std.U64)
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none => ok (done x)
  | some o2 =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        others o2
    let s ←
      sign.Step.pads { signers := i, d := a }
        {
          group := g,
          me,
          own := a1,
          s1 := v,
          s2 := v1,
          ring := v2,
          gamma := v3,
          tag := p,
          tags := p1,
          sigmas := v4,
          origin := o,
          keys := a2
        } layer i1 (Rust.toStr "serac/mask") 0#usize
    let (pad, _) ← seed_engine.prime.draw s
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        others o2
    if share.me < i2
    then let x1 ← seed_engine.prime.add x pad
         ok (cont (iter1, x1))
    else let x1 ← seed_engine.prime.sub x pad
         ok (cont (iter1, x1))

/-- [serac::sign::{serac::sign::Step}::mask]: loop 0:
    Source: 'serac/src/sign.rs' -/
@[rust_loop]
def _root_.serac.sign.Step.mask_loop
  (share : key.Share) (iter : core.ops.range.Range Std.Usize) (i : Std.U32)
  (a : Array Std.U8 64#usize) (g : key.Group) (me : Std.Usize)
  (a1 : Array Std.U8 32#usize) (v : alloc.vec.Vec (Array Std.U32 256#usize))
  (v1 : alloc.vec.Vec (Array Std.U32 256#usize))
  (v2 : alloc.vec.Vec (alloc.vec.Vec Std.U64)) (v3 : alloc.vec.Vec Std.U64)
  (p : ((alloc.vec.Vec seed_engine.fq.F) × (alloc.vec.Vec seed_engine.k.K)))
  (p1 : ((alloc.vec.Vec seed_engine.fq.F) × (alloc.vec.Vec seed_engine.k.K)))
  (v4 : alloc.vec.Vec seed_engine.fq.F) (o : seed_engine.keys.Origin)
  (a2 : Array Std.U8 64#usize) (layer : Slice (Array Std.U8 32#usize))
  (others : alloc.vec.Vec Std.Usize) (x : Std.U64) :
  Result Std.U64
  := do
  loop
    (fun (iter1, x1) => sign.Step.mask_loop.body share i a g me a1 v v1 v2 v3 p
      p1 v4 o a2 layer others iter1 x1)
    (iter, x)

/-- [serac::sign::{serac::sign::Step}::mask]:
    Source: 'serac/src/sign.rs' -/
def _root_.serac.sign.Step.mask
  (self : sign.Step) (share : key.Share)
  (layer : Slice (Array Std.U8 32#usize)) (limits : view.Limits)
  (point : Std.U64) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let others ← sign.Step.others self share.me limits
  let i ← seed_engine.prime.lagrange self.signers share.me
  let x ← seed_engine.prime.mul point i
  let i1 := alloc.vec.Vec.len others
  let x1 ←
    sign.Step.mask_loop share { start := 0#usize, «end» := i1 } self.signers
      self.d share.group share.me share.own share.s1 share.s2 share.ring
      share.gamma share.tag share.tags share.sigmas share.origin share.keys
      layer others x
  let s ← lift (Array.to_slice (Array.make 1#usize [ x1 ]))
  seed_engine.wire.put_wide out s 49#usize

/-- [serac::sign::{serac::sign::Step}::pad_stage]: loop body 0:
    Source: 'serac/src/sign.rs' -/
@[rust_loop_body]
def _root_.serac.sign.Step.pad_stage_loop.body
  (self : sign.Step) (layer : Slice (Array Std.U8 32#usize))
  (limits : view.Limits) (own : Slice (Std.Usize × Std.Usize × Std.U32))
  (stage : Std.Usize) (l : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (share : key.Share) (values : Slice Std.U32) (s : mldsa.keccak.Stream)
  («at» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × key.Share × (Slice
    Std.U32) × mldsa.keccak.Stream × Std.Usize) (Slice Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done values)
  | some i =>
    let i1 ← rule.PADS_GO_ON
    let b ← view.Limits.holds limits i1
    let s1 ←
      if b
      then ok s
      else sign.Step.pads self share layer l (Rust.toStr "serac/stage") stage
    let (_, _, i2) ← Slice.index_usize own i
    let i3 ← i2 >>> l
    let i4 ← lift (i3 &&& 1#u32)
    let (share1, values1, s2) ←
      if i4 = 1#u32
      then
        do
        let (_, i5, _) ← Slice.index_usize own i
        let i6 ← «at» + i5
        let (s3, index_mut_back) ←
          core.slice.index.Slice.index_mut
            (core.slice.index.SliceIndexRangeUsizeSlice Std.U32) values
            { start := «at», «end» := i6 }
        let (s4, s5) ← sign.pad s3 s1 (share.me < l)
        let values2 := index_mut_back s4
        ok (share, values2, s5)
      else ok (share, values, s1)
    let (_, i5, _) ← Slice.index_usize own i
    let at1 ← «at» + i5
    ok (cont (iter1, share1, values1, s2, at1))

/-- [serac::sign::{serac::sign::Step}::pad_stage]: loop 0:
    Source: 'serac/src/sign.rs' -/
@[rust_loop]
def _root_.serac.sign.Step.pad_stage_loop
  (iter : core.ops.range.Range Std.Usize) (self : sign.Step)
  (share : key.Share) (layer : Slice (Array Std.U8 32#usize))
  (limits : view.Limits) (own : Slice (Std.Usize × Std.Usize × Std.U32))
  (stage : Std.Usize) (l : Std.Usize) (values : Slice Std.U32)
  (s : mldsa.keccak.Stream) («at» : Std.Usize) :
  Result (Slice Std.U32)
  := do
  loop
    (fun (iter1, share1, values1, s1, at1) => sign.Step.pad_stage_loop.body
      self layer limits own stage l iter1 share1 values1 s1 at1)
    (iter, share, values, s, «at»)

/-- [serac::sign::{serac::sign::Step}::pad_stage]:
    Source: 'serac/src/sign.rs' -/
def _root_.serac.sign.Step.pad_stage
  (self : sign.Step) (share : key.Share)
  (layer : Slice (Array Std.U8 32#usize)) (limits : view.Limits)
  (own : Slice (Std.Usize × Std.Usize × Std.U32)) (stage : Std.Usize)
  (l : Std.Usize) (values : Slice Std.U32) :
  Result (Slice Std.U32)
  := do
  let s ← sign.Step.pads self share layer l (Rust.toStr "serac/stage") stage
  let i := Slice.len own
  sign.Step.pad_stage_loop { start := 0#usize, «end» := i } self share layer
    limits own stage l values s 0#usize

/-- [serac::sign::weigh]: loop body 1:
    Source: 'serac/src/sign.rs' -/
@[rust_loop_body]
def _root_.serac.sign.weigh_loop0_loop0.body
  (rest : Slice Std.U32) (weight : Std.U32)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some l =>
    let i ← Slice.index_usize rest l
    let i1 ← mldsa.ring.mul weight i
    let out1 ← alloc.vec.Vec.push out i1
    ok (cont (iter1, out1))

/-- [serac::sign::weigh]: loop 1:
    Source: 'serac/src/sign.rs' -/
@[rust_loop]
def _root_.serac.sign.weigh_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (rest : Slice Std.U32)
  (out : alloc.vec.Vec Std.U32) (weight : Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1) => sign.weigh_loop0_loop0.body rest weight iter1 out1)
    (iter, out)

/-- [serac::sign::weigh]: loop body 0:
    Source: 'serac/src/sign.rs' -/
@[rust_loop_body]
def _root_.serac.sign.weigh_loop0.body
  (own : Slice (Std.Usize × Std.Usize × Std.U32)) (me : Std.Usize)
  (rest : Slice Std.U32) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some b =>
    let (_, _, i) ← Slice.index_usize own b
    let weight ← seed_engine.fq.lagrange i me
    let (i1, _, _) ← Slice.index_usize own b
    let (i2, _, _) ← Slice.index_usize own b
    let (_, i3, _) ← Slice.index_usize own b
    let i4 ← i2 + i3
    let out1 ←
      sign.weigh_loop0_loop0 { start := i1, «end» := i4 } rest out weight
    ok (cont (iter1, out1))

/-- [serac::sign::weigh]: loop 0:
    Source: 'serac/src/sign.rs' -/
@[rust_loop]
def _root_.serac.sign.weigh_loop0
  (iter : core.ops.range.Range Std.Usize)
  (own : Slice (Std.Usize × Std.Usize × Std.U32)) (me : Std.Usize)
  (rest : Slice Std.U32) (out : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1) => sign.weigh_loop0.body own me rest iter1 out1)
    (iter, out)

/-- [serac::sign::weigh]:
    Source: 'serac/src/sign.rs' -/
def _root_.serac.sign.weigh
  (own : Slice (Std.Usize × Std.Usize × Std.U32)) (me : Std.Usize)
  (rest : Slice Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  let i := Slice.len rest
  let out := alloc.vec.Vec.with_capacity Std.U32 i
  let i1 := Slice.len own
  sign.weigh_loop0 { start := 0#usize, «end» := i1 } own me rest out

/-- [serac::sign::shift]: loop body 1:
    Source: 'serac/src/sign.rs' -/
@[rust_loop_body]
def _root_.serac.sign.shift_loop0_loop0.body
  (v : alloc.vec.Vec Std.U32) (i : Std.Usize)
  (product : Array Std.U32 256#usize) (iter : core.ops.range.Range Std.Usize)
  (rest : Slice Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U32))
    (Slice Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done rest)
  | some j =>
    let i1 ← 256#usize * i
    let i2 ← i1 + j
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v i2
    let i4 ← mldsa.ring.Q - 16#u32
    let i5 ← Array.index_usize product j
    let i6 ← mldsa.ring.mul i4 i5
    let i7 ← mldsa.ring.add i3 i6
    let i8 ← 256#usize * i
    let i9 ← i8 + j
    let s ← Slice.update rest i9 i7
    ok (cont (iter1, s))

/-- [serac::sign::shift]: loop 1:
    Source: 'serac/src/sign.rs' -/
@[rust_loop]
def _root_.serac.sign.shift_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U32)
  (rest : Slice Std.U32) (i : Std.Usize) (product : Array Std.U32 256#usize) :
  Result (Slice Std.U32)
  := do
  loop
    (fun (iter1, rest1) => sign.shift_loop0_loop0.body v i product iter1 rest1)
    (iter, rest)

/-- [serac::sign::shift]: loop body 0:
    Source: 'serac/src/sign.rs' -/
@[rust_loop_body]
def _root_.serac.sign.shift_loop0.body
  (share : key.Share) (i : Std.Usize) (v : alloc.vec.Vec Std.U32)
  (n : Std.Usize) (c_hat : Array Std.U32 256#usize)
  (iter : core.ops.range.Range Std.Usize) (rest : Slice Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U32))
    (Slice Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done rest)
  | some i1 =>
    let i2 ← i * n
    let i3 ← i2 + i1
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U32
        256#usize)) share.s2 i3
    let product ← mldsa.ring.multiply_out c_hat a
    let rest1 ←
      sign.shift_loop0_loop0 { start := 0#usize, «end» := 256#usize } v rest i1
        product
    let _ ←
      Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes) product
    ok (cont (iter1, rest1))

/-- [serac::sign::shift]: loop 0:
    Source: 'serac/src/sign.rs' -/
@[rust_loop]
def _root_.serac.sign.shift_loop0
  (iter : core.ops.range.Range Std.Usize) (share : key.Share) (i : Std.Usize)
  (v : alloc.vec.Vec Std.U32) (rest : Slice Std.U32) (n : Std.Usize)
  (c_hat : Array Std.U32 256#usize) :
  Result (Slice Std.U32)
  := do
  loop
    (fun (iter1, rest1) => sign.shift_loop0.body share i v n c_hat iter1 rest1)
    (iter, rest)

/-- [serac::sign::shift]:
    Source: 'serac/src/sign.rs' -/
def _root_.serac.sign.shift
  (share : key.Share) (c : Array Std.U32 256#usize) (block : attempts.Block)
  (rest : Slice Std.U32) :
  Result (Slice Std.U32)
  := do
  let i := alloc.vec.Vec.len block.points
  let n ← i / 256#usize
  let c_hat ← sign.transform c
  sign.shift_loop0 { start := 0#usize, «end» := n } share block.stage
    block.points rest n c_hat

/-- [serac::sign::opens]: loop body 0:
    Source: 'serac/src/sign.rs' -/
@[rust_loop_body]
def _root_.serac.sign.opens_loop.body
  (parts : Slice (Std.Usize × Std.Usize × Std.U32)) (me : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Std.Usize × Std.Usize × Std.U32)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Std.Usize × Std.Usize × Std.U32))) (alloc.vec.Vec (Std.Usize × Std.Usize ×
    Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some b =>
    let (_, _, i) ← Slice.index_usize parts b
    let i1 ← i >>> me
    let i2 ← lift (i1 &&& 1#u32)
    if i2 = 1#u32
    then
      let t ← Slice.index_usize parts b
      let out1 ← alloc.vec.Vec.push out t
      ok (cont (iter1, out1))
    else ok (cont (iter1, out))

/-- [serac::sign::opens]: loop 0:
    Source: 'serac/src/sign.rs' -/
@[rust_loop]
def _root_.serac.sign.opens_loop
  (iter : core.ops.range.Range Std.Usize)
  (parts : Slice (Std.Usize × Std.Usize × Std.U32)) (me : Std.Usize)
  (out : alloc.vec.Vec (Std.Usize × Std.Usize × Std.U32)) :
  Result (alloc.vec.Vec (Std.Usize × Std.Usize × Std.U32))
  := do
  loop
    (fun (iter1, out1) => sign.opens_loop.body parts me iter1 out1)
    (iter, out)

/-- [serac::sign::opens]:
    Source: 'serac/src/sign.rs' -/
def _root_.serac.sign.opens
  (parts : Slice (Std.Usize × Std.Usize × Std.U32)) (me : Std.Usize) :
  Result (alloc.vec.Vec (Std.Usize × Std.Usize × Std.U32))
  := do
  let i := Slice.len parts
  sign.opens_loop { start := 0#usize, «end» := i } parts me (alloc.vec.Vec.new
    (Std.Usize × Std.Usize × Std.U32))

/-- [serac::sign::{serac::sign::Step}::stage]: loop body 0:
    Source: 'serac/src/sign.rs' -/
@[rust_loop_body]
def _root_.serac.sign.Step.stage_loop.body
  (self : sign.Step) (g : key.Group) (i : Std.Usize)
  (a : Array Std.U8 32#usize) (v : alloc.vec.Vec (Array Std.U32 256#usize))
  (v1 : alloc.vec.Vec (Array Std.U32 256#usize))
  (v2 : alloc.vec.Vec (alloc.vec.Vec Std.U64)) (v3 : alloc.vec.Vec Std.U64)
  (p : ((alloc.vec.Vec seed_engine.fq.F) × (alloc.vec.Vec seed_engine.k.K)))
  (p1 : ((alloc.vec.Vec seed_engine.fq.F) × (alloc.vec.Vec seed_engine.k.K)))
  (v4 : alloc.vec.Vec seed_engine.fq.F) (o : seed_engine.keys.Origin)
  (a1 : Array Std.U8 64#usize) (layer : Slice (Array Std.U8 32#usize))
  (limits : view.Limits) (block : attempts.Block)
  (own : alloc.vec.Vec (Std.Usize × Std.Usize × Std.U32))
  (others : alloc.vec.Vec Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (values : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none => ok (done values)
  | some o2 =>
    let s := alloc.vec.Vec.deref own
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        others o2
    let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut values)
    let s2 ←
      sign.Step.pad_stage self
        {
          group := g,
          me := i,
          own := a,
          s1 := v,
          s2 := v1,
          ring := v2,
          gamma := v3,
          tag := p,
          tags := p1,
          sigmas := v4,
          origin := o,
          keys := a1
        } layer limits s block.stage i1 s1
    let values1 := deref_mut_back s2
    ok (cont (iter1, values1))

/-- [serac::sign::{serac::sign::Step}::stage]: loop 0:
    Source: 'serac/src/sign.rs' -/
@[rust_loop]
def _root_.serac.sign.Step.stage_loop
  (iter : core.ops.range.Range Std.Usize) (self : sign.Step) (g : key.Group)
  (i : Std.Usize) (a : Array Std.U8 32#usize)
  (v : alloc.vec.Vec (Array Std.U32 256#usize))
  (v1 : alloc.vec.Vec (Array Std.U32 256#usize))
  (v2 : alloc.vec.Vec (alloc.vec.Vec Std.U64)) (v3 : alloc.vec.Vec Std.U64)
  (p : ((alloc.vec.Vec seed_engine.fq.F) × (alloc.vec.Vec seed_engine.k.K)))
  (p1 : ((alloc.vec.Vec seed_engine.fq.F) × (alloc.vec.Vec seed_engine.k.K)))
  (v4 : alloc.vec.Vec seed_engine.fq.F) (o : seed_engine.keys.Origin)
  (a1 : Array Std.U8 64#usize) (layer : Slice (Array Std.U8 32#usize))
  (limits : view.Limits) (block : attempts.Block)
  (own : alloc.vec.Vec (Std.Usize × Std.Usize × Std.U32))
  (others : alloc.vec.Vec Std.Usize) (values : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, values1) => sign.Step.stage_loop.body self g i a v v1 v2 v3 p
      p1 v4 o a1 layer limits block own others iter1 values1)
    (iter, values)

/-- [serac::sign::{serac::sign::Step}::stage]:
    Source: 'serac/src/sign.rs' -/
def _root_.serac.sign.Step.stage
  (self : sign.Step) (share : key.Share)
  (layer : Slice (Array Std.U8 32#usize)) (limits : view.Limits)
  (view1 : view.View) (block : attempts.Block) (rest : Slice Std.U32)
  (out : alloc.vec.Vec Std.U8) :
  Result ((Slice Std.U32) × (alloc.vec.Vec Std.U8))
  := do
  let rest1 ← sign.shift share view1.c block rest
  let s := alloc.vec.Vec.deref view1.parts
  let own ← sign.opens s share.me
  let others ← sign.Step.others self share.me limits
  let s1 := alloc.vec.Vec.deref own
  let values ← sign.weigh s1 share.me rest1
  let i := alloc.vec.Vec.len others
  let values1 ←
    sign.Step.stage_loop { start := 0#usize, «end» := i } self share.group
      share.me share.own share.s1 share.s2 share.ring share.gamma share.tag
      share.tags share.sigmas share.origin share.keys layer limits block own
      others values
  let s2 := alloc.vec.Vec.deref values1
  let out1 ← seed_engine.wire.put_values out s2 23#usize
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes) values1
  ok (rest1, out1)

/-- [serac::sign::{serac::sign::Step}::response]: loop body 1:
    Source: 'serac/src/sign.rs' -/
@[rust_loop_body]
def _root_.serac.sign.Step.response_loop0_loop0.body
  (attempt : attempts.Attempt) (weight : Std.U32) (i : Std.Usize)
  (product : Array Std.U32 256#usize) (iter : core.ops.range.Range Std.Usize)
  (z : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (attempts.Attempt × (alloc.vec.Vec Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (attempt, z))
  | some j =>
    let i1 ← 256#usize * i
    let i2 ← i1 + j
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
        attempt.y i2
    let i4 ← Array.index_usize product j
    let i5 ← mldsa.ring.mul weight i4
    let i6 ← mldsa.ring.add i3 i5
    let i7 ← 256#usize * i
    let i8 ← i7 + j
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32) z
        i8
    let z1 := index_mut_back i6
    ok (cont (iter1, z1))

/-- [serac::sign::{serac::sign::Step}::response]: loop 1:
    Source: 'serac/src/sign.rs' -/
@[rust_loop]
def _root_.serac.sign.Step.response_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (attempt : attempts.Attempt)
  (weight : Std.U32) (z : alloc.vec.Vec Std.U32) (i : Std.Usize)
  (product : Array Std.U32 256#usize) :
  Result (attempts.Attempt × (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, z1) => sign.Step.response_loop0_loop0.body attempt weight i
      product iter1 z1)
    (iter, z)

/-- [serac::sign::{serac::sign::Step}::response]: loop body 0:
    Source: 'serac/src/sign.rs' -/
@[rust_loop_body]
def _root_.serac.sign.Step.response_loop0.body
  (v : alloc.vec.Vec (Array Std.U32 256#usize)) (weight : Std.U32)
  (c_hat : Array Std.U32 256#usize) (iter : core.ops.range.Range Std.Usize)
  (attempt : attempts.Attempt) (z : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × attempts.Attempt ×
    (alloc.vec.Vec Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done z)
  | some i =>
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U32
        256#usize)) v i
    let product ← mldsa.ring.multiply_out c_hat a
    let (attempt1, z1) ←
      sign.Step.response_loop0_loop0 { start := 0#usize, «end» := 256#usize }
        attempt weight z i product
    let _ ←
      Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes) product
    ok (cont (iter1, attempt1, z1))

/-- [serac::sign::{serac::sign::Step}::response]: loop 0:
    Source: 'serac/src/sign.rs' -/
@[rust_loop]
def _root_.serac.sign.Step.response_loop0
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array Std.U32 256#usize)) (attempt : attempts.Attempt)
  (weight : Std.U32) (c_hat : Array Std.U32 256#usize)
  (z : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, attempt1, z1) => sign.Step.response_loop0.body v weight c_hat
      iter1 attempt1 z1)
    (iter, attempt, z)

/-- [serac::sign::{serac::sign::Step}::response]:
    Source: 'serac/src/sign.rs' -/
def _root_.serac.sign.Step.response
  (self : sign.Step) (share : key.Share) (view1 : view.View)
  (attempt : attempts.Attempt) :
  Result (alloc.vec.Vec Std.U32)
  := do
  let weight ← seed_engine.fq.lagrange self.signers share.me
  let c_hat ← sign.transform view1.c
  let z ← alloc.vec.from_elem core.clone.CloneU32 0#u32 profile.NONCE
  sign.Step.response_loop0 { start := 0#usize, «end» := 5#usize } share.s1
    attempt weight c_hat z

/-- [serac::sign::element]:
    Source: 'serac/src/sign.rs' -/
def _root_.serac.sign.element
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

/-- [serac::sign::packed]: loop body 0:
    Source: 'serac/src/sign.rs' -/
@[rust_loop_body]
def _root_.serac.sign.packed_loop.body
  (view1 : view.View) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec seed_engine.k.K) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    seed_engine.k.K)) (alloc.vec.Vec seed_engine.k.K))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let s := alloc.vec.Vec.deref view1.top
    let k ← sign.element s i
    let out1 ← alloc.vec.Vec.push out k
    ok (cont (iter1, out1))

/-- [serac::sign::packed]: loop 0:
    Source: 'serac/src/sign.rs' -/
@[rust_loop]
def _root_.serac.sign.packed_loop
  (iter : core.ops.range.Range Std.Usize) (view1 : view.View)
  (out : alloc.vec.Vec seed_engine.k.K) :
  Result (alloc.vec.Vec seed_engine.k.K)
  := do
  loop
    (fun (iter1, out1) => sign.packed_loop.body view1 iter1 out1)
    (iter, out)

/-- [serac::sign::packed]:
    Source: 'serac/src/sign.rs' -/
def _root_.serac.sign.packed
  (view1 : view.View) : Result (alloc.vec.Vec seed_engine.k.K) := do
  let out := alloc.vec.Vec.with_capacity seed_engine.k.K 24#usize
  sign.packed_loop { start := 0#usize, «end» := 24#usize } view1 out

/-- [serac::sign::opened]: loop body 0:
    Source: 'serac/src/sign.rs' -/
@[rust_loop_body]
def _root_.serac.sign.opened_loop.body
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
    let a := Array.repeat 256#usize 0#u32
    let a1 := Array.repeat 5#usize a
    let s1 ← lift (Array.to_slice a1)
    let s2 ← lift (Array.to_slice low)
    let f ← nunatak_cores.key.slot s1 s2 s
    let out1 ← alloc.vec.Vec.push out f
    ok (cont (iter1, out1))

/-- [serac::sign::opened]: loop 0:
    Source: 'serac/src/sign.rs' -/
@[rust_loop]
def _root_.serac.sign.opened_loop
  (iter : core.ops.range.Range Std.Usize)
  (low : Array (Array Std.U32 256#usize) 6#usize)
  (out : alloc.vec.Vec seed_engine.fq.F) :
  Result (alloc.vec.Vec seed_engine.fq.F)
  := do
  loop
    (fun (iter1, out1) => sign.opened_loop.body low iter1 out1)
    (iter, out)

/-- [serac::sign::opened]:
    Source: 'serac/src/sign.rs' -/
def _root_.serac.sign.opened
  (view1 : view.View) : Result (alloc.vec.Vec seed_engine.fq.F) := do
  let a := Array.repeat 256#usize 0#u32
  let low := Array.repeat 6#usize a
  let out :=
    alloc.vec.Vec.with_capacity seed_engine.fq.F nunatak_cores.key.SLOTS
  let (s, to_slice_mut_back) ← lift (Array.to_slice_mut low)
  let (s1, as_flattened_mut_back) ← core.slice.SliceArray.as_flattened_mut s
  let s2 := alloc.vec.Vec.deref view1.low
  let s3 ← core.slice.Slice.copy_from_slice core.marker.CopyU32 s1 s2
  let s4 := as_flattened_mut_back s3
  let low1 := to_slice_mut_back s4
  let (s5, to_slice_mut_back1) ← lift (Array.to_slice_mut low1)
  let s6 ← mldsa.ring.vector_ntt s5 6#usize
  let low2 := to_slice_mut_back1 s6
  sign.opened_loop { start := 0#usize, «end» := nunatak_cores.key.SLOTS } low2
    out

/-- [serac::sign::check]: loop body 0:
    Source: 'serac/src/sign.rs' -/
@[rust_loop_body]
def _root_.serac.sign.check_loop.body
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

/-- [serac::sign::check]: loop 0:
    Source: 'serac/src/sign.rs' -/
@[rust_loop]
def _root_.serac.sign.check_loop
  (iter : core.ops.range.Range Std.Usize) (x : seed_engine.fq.F)
  (differs : Std.U64) :
  Result (seed_engine.fq.F × Std.U64)
  := do
  loop
    (fun (iter1, x1, differs1) => sign.check_loop.body iter1 x1 differs1)
    (iter, x, differs)

/-- [serac::sign::check]:
    Source: 'serac/src/sign.rs' -/
def _root_.serac.sign.check
  (share : key.Share) (view1 : view.View)
  (own : (seed_engine.fq.F × seed_engine.k.K))
  (sums : (seed_engine.fq.F × seed_engine.k.K)) :
  Result Bool
  := do
  let opened ← sign.opened view1
  let bits ← sign.packed view1
  let (f, k) := own
  let (f1, k1) := sums
  let f2 ← seed_engine.fq.F.plus f f1
  let (v, v1) := share.tag
  let s := alloc.vec.Vec.deref v
  let s1 := alloc.vec.Vec.deref opened
  let f3 ← seed_engine.fq.F.dot s s1
  let x ← seed_engine.fq.F.minus f2 f3
  let k2 ← seed_engine.k.K.plus k k1
  let s2 := alloc.vec.Vec.deref v1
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

/-- [serac::sign::pad_bits]: loop body 0:
    Source: 'serac/src/sign.rs' -/
@[rust_loop_body]
def _root_.serac.sign.pad_bits_loop.body
  (pad : alloc.vec.Vec Std.U8) (iter : core.ops.range.Range Std.Usize)
  (words : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done words)
  | some b =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) pad b
    let i1 ← lift (UScalar.cast .U64 i)
    let i2 ← b % 8#usize
    let i3 ← 8#usize * i2
    let i4 ← i1 <<< i3
    let i5 ← b / 8#usize
    let i6 ← Slice.index_usize words i5
    let i7 ← lift (i6 ^^^ i4)
    let s ← Slice.update words i5 i7
    ok (cont (iter1, s))

/-- [serac::sign::pad_bits]: loop 0:
    Source: 'serac/src/sign.rs' -/
@[rust_loop]
def _root_.serac.sign.pad_bits_loop
  (iter : core.ops.range.Range Std.Usize) (words : Slice Std.U64)
  (pad : alloc.vec.Vec Std.U8) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, words1) => sign.pad_bits_loop.body pad iter1 words1)
    (iter, words)

/-- [serac::sign::pad_bits]:
    Source: 'serac/src/sign.rs' -/
def _root_.serac.sign.pad_bits
  (words : Slice Std.U64) (s : mldsa.keccak.Stream) (len : Std.Usize) :
  Result ((Slice Std.U64) × mldsa.keccak.Stream)
  := do
  let pad ← alloc.vec.from_elem core.clone.CloneU8 0#u8 len
  let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut pad)
  let (s2, s3) ← mldsa.keccak.Stream.squeeze s s1
  let pad1 := deref_mut_back s3
  let words1 ← sign.pad_bits_loop { start := 0#usize, «end» := len } words pad1
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) pad1
  ok (words1, s2)

/-- [serac::sign::{serac::sign::Step}::pad_top]: loop body 0:
    Source: 'serac/src/sign.rs' -/
@[rust_loop_body]
def _root_.serac.sign.Step.pad_top_loop.body
  (limits : view.Limits) (own : Slice (Std.Usize × Std.Usize × Std.U32))
  (l : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (tops : Slice (alloc.vec.Vec Std.U64)) (s : mldsa.keccak.Stream) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (alloc.vec.Vec
    Std.U64)) × mldsa.keccak.Stream) (Slice (alloc.vec.Vec Std.U64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done tops)
  | some i =>
    let (_, _, i1) ← Slice.index_usize own i
    let i2 ← i1 >>> l
    let i3 ← lift (i2 &&& 1#u32)
    if i3 = 1#u32
    then
      let (v, index_mut_back) ← Slice.index_mut_usize tops i
      let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut v)
      let t ← Slice.index_usize own i
      let i4 ← view.Limits.top_bytes limits t
      let (s2, s3) ← sign.pad_bits s1 s i4
      let v1 := deref_mut_back s2
      let s4 := index_mut_back v1
      ok (cont (iter1, s4, s3))
    else ok (cont (iter1, tops, s))

/-- [serac::sign::{serac::sign::Step}::pad_top]: loop 0:
    Source: 'serac/src/sign.rs' -/
@[rust_loop]
def _root_.serac.sign.Step.pad_top_loop
  (iter : core.ops.range.Range Std.Usize) (limits : view.Limits)
  (own : Slice (Std.Usize × Std.Usize × Std.U32)) (l : Std.Usize)
  (tops : Slice (alloc.vec.Vec Std.U64)) (s : mldsa.keccak.Stream) :
  Result (Slice (alloc.vec.Vec Std.U64))
  := do
  loop
    (fun (iter1, tops1, s1) => sign.Step.pad_top_loop.body limits own l iter1
      tops1 s1)
    (iter, tops, s)

/-- [serac::sign::{serac::sign::Step}::pad_top]:
    Source: 'serac/src/sign.rs' -/
def _root_.serac.sign.Step.pad_top
  (self : sign.Step) (share : key.Share)
  (layer : Slice (Array Std.U8 32#usize)) (limits : view.Limits)
  (own : Slice (Std.Usize × Std.Usize × Std.U32)) (l : Std.Usize)
  (tops : Slice (alloc.vec.Vec Std.U64)) :
  Result (Slice (alloc.vec.Vec Std.U64))
  := do
  let s ← sign.Step.pads self share layer l (Rust.toStr "serac/top") 0#usize
  let i := Slice.len own
  sign.Step.pad_top_loop { start := 0#usize, «end» := i } limits own l tops s

/-- [serac::sign::put_digits]:
    Source: 'serac/src/sign.rs' -/
def _root_.serac.sign.put_digits
  (out : alloc.vec.Vec Std.U8) (words : Slice Std.U64) (count : Std.Usize) :
  Result ((alloc.vec.Vec Std.U8) × (Slice Std.U64))
  := do
  let b ← core.num.Usize.is_multiple_of count 64#usize
  let words1 ←
    if b
    then ok words
    else
      do
      let i ← count % 64#usize
      let i1 ← 1#u64 <<< i
      let i2 ← i1 - 1#u64
      let i3 ← count / 64#usize
      let i4 ← Slice.index_usize words i3
      let i5 ← lift (i4 &&& i2)
      Slice.update words i3 i5
  let out1 ← seed_engine.wire.put_bits out words1 count
  ok (out1, words1)

/-- [serac::sign::cut]: loop body 0:
    Source: 'serac/src/sign.rs' -/
@[rust_loop_body]
def _root_.serac.sign.cut_loop.body
  (f : nunatak_cores.profile.Form) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (i4 : Std.Usize) (i5 : Std.Usize)
  (i6 : Std.Usize) (a : Array Std.Usize 4#usize) (i7 : Std.Usize)
  (i8 : Std.Usize) (b : Bool) (words : Slice Std.U64) («from» : Std.Usize)
  (len : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i9 =>
    let i10 ← i9 / i2
    let i11 ← i10 * profile.CORE
    let i12 ← i9 % i2
    let i13 ←
      nunatak_cores.profile.Profile.block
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
    let i14 ← i12 * i13
    let i15 ← i11 + i14
    let «at» ← i15 + «from»
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut out)
    let i16 ← i9 * len
    let s1 ← seed_engine.wire.copy_bits s i16 words «at» len
    let out1 := deref_mut_back s1
    ok (cont (iter1, out1))

/-- [serac::sign::cut]: loop 0:
    Source: 'serac/src/sign.rs' -/
@[rust_loop]
def _root_.serac.sign.cut_loop
  (iter : core.ops.range.Range Std.Usize) (f : nunatak_cores.profile.Form)
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (i4 : Std.Usize) (i5 : Std.Usize) (i6 : Std.Usize)
  (a : Array Std.Usize 4#usize) (i7 : Std.Usize) (i8 : Std.Usize) (b : Bool)
  (words : Slice Std.U64) («from» : Std.Usize) (len : Std.Usize)
  (out : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, out1) => sign.cut_loop.body f i i1 i2 i3 i4 i5 i6 a i7 i8 b
      words «from» len iter1 out1)
    (iter, out)

/-- [serac::sign::cut]:
    Source: 'serac/src/sign.rs' -/
def _root_.serac.sign.cut
  (c : nunatak_cores.profile.Profile) (words : Slice Std.U64)
  («from» : Std.Usize) (len : Std.Usize) :
  Result (alloc.vec.Vec Std.U64)
  := do
  let i ← 4#usize * c.stages
  let i1 ← i * len
  let i2 ← core.num.Usize.div_ceil i1 64#usize
  let out ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i2
  let i3 ← 4#usize * c.stages
  sign.cut_loop { start := 0#usize, «end» := i3 } c.form c.n c.f c.stages
    c.nonce_digits c.block_digits c.middle c.cell_bits c.masks c.slots
    c.approvers c.sealed words «from» len out

/-- [serac::sign::add_planes]: loop body 2:
    Source: 'serac/src/sign.rs' -/
@[rust_loop_body]
def _root_.serac.sign.add_planes_loop0_loop0_loop0.body
  (attempt : attempts.Attempt) (mask : Slice Std.U64) (w : Std.Usize)
  (c : Std.Usize) (digit : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (words : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    ((Slice Std.U64) × attempts.Attempt))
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

/-- [serac::sign::add_planes]: loop 2:
    Source: 'serac/src/sign.rs' -/
@[rust_loop]
def _root_.serac.sign.add_planes_loop0_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (words : Slice Std.U64)
  (attempt : attempts.Attempt) (mask : Slice Std.U64) (w : Std.Usize)
  (c : Std.Usize) (digit : Std.Usize) :
  Result ((Slice Std.U64) × attempts.Attempt)
  := do
  loop
    (fun (iter1, words1) => sign.add_planes_loop0_loop0_loop0.body attempt mask
      w c digit iter1 words1)
    (iter, words)

/-- [serac::sign::add_planes]: loop body 1:
    Source: 'serac/src/sign.rs' -/
@[rust_loop_body]
def _root_.serac.sign.add_planes_loop0_loop0.body
  (mask : Slice Std.U64) (w : Std.Usize) (c : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (words : Slice Std.U64)
  (attempt : attempts.Attempt) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64) ×
    attempts.Attempt) ((Slice Std.U64) × attempts.Attempt))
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

/-- [serac::sign::add_planes]: loop 1:
    Source: 'serac/src/sign.rs' -/
@[rust_loop]
def _root_.serac.sign.add_planes_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (words : Slice Std.U64)
  (attempt : attempts.Attempt) (mask : Slice Std.U64) (w : Std.Usize)
  (c : Std.Usize) :
  Result ((Slice Std.U64) × attempts.Attempt)
  := do
  loop
    (fun (iter1, words1, attempt1) => sign.add_planes_loop0_loop0.body mask w c
      iter1 words1 attempt1)
    (iter, words, attempt)

/-- [serac::sign::add_planes]: loop body 0:
    Source: 'serac/src/sign.rs' -/
@[rust_loop_body]
def _root_.serac.sign.add_planes_loop0.body
  (mask : Slice Std.U64) (i : Std.Usize) (i1 : Std.U8) (w : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (words : Slice Std.U64)
  (attempt : attempts.Attempt) (column : Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64) ×
    attempts.Attempt × Std.U8) (Slice Std.U64))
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

/-- [serac::sign::add_planes]: loop 0:
    Source: 'serac/src/sign.rs' -/
@[rust_loop]
def _root_.serac.sign.add_planes_loop0
  (iter : core.ops.range.Range Std.Usize) (words : Slice Std.U64)
  (attempt : attempts.Attempt) (mask : Slice Std.U64) (i : Std.Usize)
  (i1 : Std.U8) (column : Std.U8) (w : Std.Usize) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, words1, attempt1, column1) => sign.add_planes_loop0.body mask
      i i1 w iter1 words1 attempt1 column1)
    (iter, words, attempt, column)

/-- [serac::sign::add_planes]:
    Source: 'serac/src/sign.rs' -/
def _root_.serac.sign.add_planes
  (words : Slice Std.U64) (attempt : attempts.Attempt) (mask : Slice Std.U64)
  (e : seed_engine.small.Small) (column : Std.U8) :
  Result (Slice Std.U64)
  := do
  let w ← profile.CORE / 64#usize
  sign.add_planes_loop0 { start := 0#usize, «end» := e.m } words attempt mask
    e.m e.low column w

/-- [serac::sign::digits]: loop body 0:
    Source: 'serac/src/sign.rs' -/
@[rust_loop_body]
def _root_.serac.sign.digits_loop.body
  (i : Std.Usize) (limits : view.Limits) (attempt : attempts.Attempt)
  (part : (Std.Usize × Std.Usize × Std.U32)) (f : nunatak_cores.profile.Form)
  (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize) (i4 : Std.Usize)
  (i5 : Std.Usize) (i6 : Std.Usize) (i7 : Std.Usize)
  (a : Array Std.Usize 4#usize) (i8 : Std.Usize) (i9 : Std.Usize) (b : Bool)
  (e : seed_engine.small.Small) (iter : core.ops.range.Range Std.Usize)
  (words : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) ((Std.Usize × Std.Usize × Std.U32) × (alloc.vec.Vec Std.U64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (part, words))
  | some s =>
    let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut words)
    let (_, a1) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        ((alloc.vec.Vec (Std.Usize × Std.Usize)) × (Array Std.U64 24#usize)))
        limits.slots s
    let s2 ← lift (Array.to_slice a1)
    let (_, _, i10) := part
    let i11 ←
      nunatak_cores.profile.Profile.slot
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
    let i12 ← seed_engine.small.Small.lagrange_at e i10 i i11
    let s3 ← sign.add_planes s1 attempt s2 e i12
    let words1 := deref_mut_back s3
    ok (cont (iter1, words1))

/-- [serac::sign::digits]: loop 0:
    Source: 'serac/src/sign.rs' -/
@[rust_loop]
def _root_.serac.sign.digits_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (limits : view.Limits) (attempt : attempts.Attempt)
  (part : (Std.Usize × Std.Usize × Std.U32)) (f : nunatak_cores.profile.Form)
  (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize) (i4 : Std.Usize)
  (i5 : Std.Usize) (i6 : Std.Usize) (i7 : Std.Usize)
  (a : Array Std.Usize 4#usize) (i8 : Std.Usize) (i9 : Std.Usize) (b : Bool)
  (words : alloc.vec.Vec Std.U64) (e : seed_engine.small.Small) :
  Result ((Std.Usize × Std.Usize × Std.U32) × (alloc.vec.Vec Std.U64))
  := do
  loop
    (fun (iter1, words1) => sign.digits_loop.body i limits attempt part f i1 i2
      i3 i4 i5 i6 i7 a i8 i9 b e iter1 words1)
    (iter, words)

/-- [serac::sign::digits]:
    Source: 'serac/src/sign.rs' -/
def _root_.serac.sign.digits
  (share : key.Share) (limits : view.Limits) (attempt : attempts.Attempt)
  (part : (Std.Usize × Std.Usize × Std.U32)) :
  Result (alloc.vec.Vec Std.U64)
  := do
  let i ← 4#usize * profile.CORE
  let i1 ← i / 64#usize
  let words ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i1
  let e ← nunatak_cores.profile.Profile.small share.group.profile.cores
  let (part1, words1) ←
    sign.digits_loop
      { start := 0#usize, «end» := share.group.profile.cores.slots } 
      share.me limits attempt part share.group.profile.cores.form
      share.group.profile.cores.n share.group.profile.cores.f
      share.group.profile.cores.stages share.group.profile.cores.nonce_digits
      share.group.profile.cores.block_digits share.group.profile.cores.middle
      share.group.profile.cores.cell_bits share.group.profile.cores.masks
      share.group.profile.cores.slots share.group.profile.cores.approvers
      share.group.profile.cores.sealed words e
  let s := alloc.vec.Vec.deref words1
  let (i2, i3, _) := part1
  let out ← sign.cut share.group.profile.cores s i2 i3
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes) words1
  ok out

/-- [serac::sign::{serac::sign::Step}::top]: loop body 0:
    Source: 'serac/src/sign.rs' -/
@[rust_loop_body]
def _root_.serac.sign.Step.top_loop0.body
  (g : key.Group) (i : Std.Usize) (a : Array Std.U8 32#usize)
  (v : alloc.vec.Vec (Array Std.U32 256#usize))
  (v1 : alloc.vec.Vec (Array Std.U32 256#usize))
  (v2 : alloc.vec.Vec (alloc.vec.Vec Std.U64)) (v3 : alloc.vec.Vec Std.U64)
  (p : ((alloc.vec.Vec seed_engine.fq.F) × (alloc.vec.Vec seed_engine.k.K)))
  (p1 : ((alloc.vec.Vec seed_engine.fq.F) × (alloc.vec.Vec seed_engine.k.K)))
  (v4 : alloc.vec.Vec seed_engine.fq.F) (o : seed_engine.keys.Origin)
  (a1 : Array Std.U8 64#usize) (limits : view.Limits)
  (attempt : attempts.Attempt)
  (own : alloc.vec.Vec (Std.Usize × Std.Usize × Std.U32))
  (iter : core.ops.range.Range Std.Usize)
  (tops : alloc.vec.Vec (alloc.vec.Vec Std.U64)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U64))) (alloc.vec.Vec (alloc.vec.Vec Std.U64)))
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none => ok (done tops)
  | some i1 =>
    let t ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
        Std.Usize × Std.U32)) own i1
    let v5 ←
      sign.digits
        {
          group := g,
          me := i,
          own := a,
          s1 := v,
          s2 := v1,
          ring := v2,
          gamma := v3,
          tag := p,
          tags := p1,
          sigmas := v4,
          origin := o,
          keys := a1
        } limits attempt t
    let tops1 ← alloc.vec.Vec.push tops v5
    ok (cont (iter1, tops1))

/-- [serac::sign::{serac::sign::Step}::top]: loop 0:
    Source: 'serac/src/sign.rs' -/
@[rust_loop]
def _root_.serac.sign.Step.top_loop0
  (iter : core.ops.range.Range Std.Usize) (g : key.Group) (i : Std.Usize)
  (a : Array Std.U8 32#usize) (v : alloc.vec.Vec (Array Std.U32 256#usize))
  (v1 : alloc.vec.Vec (Array Std.U32 256#usize))
  (v2 : alloc.vec.Vec (alloc.vec.Vec Std.U64)) (v3 : alloc.vec.Vec Std.U64)
  (p : ((alloc.vec.Vec seed_engine.fq.F) × (alloc.vec.Vec seed_engine.k.K)))
  (p1 : ((alloc.vec.Vec seed_engine.fq.F) × (alloc.vec.Vec seed_engine.k.K)))
  (v4 : alloc.vec.Vec seed_engine.fq.F) (o : seed_engine.keys.Origin)
  (a1 : Array Std.U8 64#usize) (limits : view.Limits)
  (attempt : attempts.Attempt)
  (own : alloc.vec.Vec (Std.Usize × Std.Usize × Std.U32))
  (tops : alloc.vec.Vec (alloc.vec.Vec Std.U64)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U64))
  := do
  loop
    (fun (iter1, tops1) => sign.Step.top_loop0.body g i a v v1 v2 v3 p p1 v4 o
      a1 limits attempt own iter1 tops1)
    (iter, tops)

/-- [serac::sign::{serac::sign::Step}::top]: loop body 1:
    Source: 'serac/src/sign.rs' -/
@[rust_loop_body]
def _root_.serac.sign.Step.top_loop1.body
  (self : sign.Step) (g : key.Group) (i : Std.Usize)
  (a : Array Std.U8 32#usize) (v : alloc.vec.Vec (Array Std.U32 256#usize))
  (v1 : alloc.vec.Vec (Array Std.U32 256#usize))
  (v2 : alloc.vec.Vec (alloc.vec.Vec Std.U64)) (v3 : alloc.vec.Vec Std.U64)
  (p : ((alloc.vec.Vec seed_engine.fq.F) × (alloc.vec.Vec seed_engine.k.K)))
  (p1 : ((alloc.vec.Vec seed_engine.fq.F) × (alloc.vec.Vec seed_engine.k.K)))
  (v4 : alloc.vec.Vec seed_engine.fq.F) (o : seed_engine.keys.Origin)
  (a1 : Array Std.U8 64#usize) (layer : Slice (Array Std.U8 32#usize))
  (limits : view.Limits)
  (own : alloc.vec.Vec (Std.Usize × Std.Usize × Std.U32))
  (others : alloc.vec.Vec Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (tops : alloc.vec.Vec (alloc.vec.Vec Std.U64)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U64))) (alloc.vec.Vec (alloc.vec.Vec Std.U64)))
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none => ok (done tops)
  | some o2 =>
    let s := alloc.vec.Vec.deref own
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        others o2
    let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut tops)
    let s2 ←
      sign.Step.pad_top self
        {
          group := g,
          me := i,
          own := a,
          s1 := v,
          s2 := v1,
          ring := v2,
          gamma := v3,
          tag := p,
          tags := p1,
          sigmas := v4,
          origin := o,
          keys := a1
        } layer limits s i1 s1
    let tops1 := deref_mut_back s2
    ok (cont (iter1, tops1))

/-- [serac::sign::{serac::sign::Step}::top]: loop 1:
    Source: 'serac/src/sign.rs' -/
@[rust_loop]
def _root_.serac.sign.Step.top_loop1
  (iter : core.ops.range.Range Std.Usize) (self : sign.Step) (g : key.Group)
  (i : Std.Usize) (a : Array Std.U8 32#usize)
  (v : alloc.vec.Vec (Array Std.U32 256#usize))
  (v1 : alloc.vec.Vec (Array Std.U32 256#usize))
  (v2 : alloc.vec.Vec (alloc.vec.Vec Std.U64)) (v3 : alloc.vec.Vec Std.U64)
  (p : ((alloc.vec.Vec seed_engine.fq.F) × (alloc.vec.Vec seed_engine.k.K)))
  (p1 : ((alloc.vec.Vec seed_engine.fq.F) × (alloc.vec.Vec seed_engine.k.K)))
  (v4 : alloc.vec.Vec seed_engine.fq.F) (o : seed_engine.keys.Origin)
  (a1 : Array Std.U8 64#usize) (layer : Slice (Array Std.U8 32#usize))
  (limits : view.Limits)
  (own : alloc.vec.Vec (Std.Usize × Std.Usize × Std.U32))
  (others : alloc.vec.Vec Std.Usize)
  (tops : alloc.vec.Vec (alloc.vec.Vec Std.U64)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U64))
  := do
  loop
    (fun (iter1, tops1) => sign.Step.top_loop1.body self g i a v v1 v2 v3 p p1
      v4 o a1 layer limits own others iter1 tops1)
    (iter, tops)

/-- [serac::sign::{serac::sign::Step}::top]: loop body 2:
    Source: 'serac/src/sign.rs' -/
@[rust_loop_body]
def _root_.serac.sign.Step.top_loop2.body
  (g : key.Group) (own : alloc.vec.Vec (Std.Usize × Std.Usize × Std.U32))
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8)
  (tops : alloc.vec.Vec (alloc.vec.Vec Std.U64)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8) × (alloc.vec.Vec (alloc.vec.Vec Std.U64))) ((alloc.vec.Vec Std.U8)
    × (alloc.vec.Vec (alloc.vec.Vec Std.U64))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, tops))
  | some i =>
    let (v, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec Std.U64)) tops i
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut v)
    let i1 ← 4#usize * g.profile.cores.stages
    let (_, i2, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
        Std.Usize × Std.U32)) own i
    let i3 ← i1 * i2
    let (out1, s1) ← sign.put_digits out s i3
    let v1 := deref_mut_back s1
    let tops1 := index_mut_back v1
    ok (cont (iter1, out1, tops1))

/-- [serac::sign::{serac::sign::Step}::top]: loop 2:
    Source: 'serac/src/sign.rs' -/
@[rust_loop]
def _root_.serac.sign.Step.top_loop2
  (iter : core.ops.range.Range Std.Usize) (g : key.Group)
  (out : alloc.vec.Vec Std.U8)
  (own : alloc.vec.Vec (Std.Usize × Std.Usize × Std.U32))
  (tops : alloc.vec.Vec (alloc.vec.Vec Std.U64)) :
  Result ((alloc.vec.Vec Std.U8) × (alloc.vec.Vec (alloc.vec.Vec Std.U64)))
  := do
  loop
    (fun (iter1, out1, tops1) => sign.Step.top_loop2.body g own iter1 out1
      tops1)
    (iter, out, tops)

/-- [serac::sign::{serac::sign::Step}::top]:
    Source: 'serac/src/sign.rs' -/
def _root_.serac.sign.Step.top
  (self : sign.Step) (share : key.Share)
  (layer : Slice (Array Std.U8 32#usize)) (limits : view.Limits)
  (view1 : view.View) (attempt : attempts.Attempt) (out : alloc.vec.Vec Std.U8)
  :
  Result (alloc.vec.Vec Std.U8)
  := do
  let s := alloc.vec.Vec.deref view1.parts
  let own ← sign.opens s share.me
  let others ← sign.Step.others self share.me limits
  let i := alloc.vec.Vec.len own
  let tops ←
    sign.Step.top_loop0 { start := 0#usize, «end» := i } share.group 
      share.me share.own share.s1 share.s2 share.ring share.gamma share.tag
      share.tags share.sigmas share.origin share.keys limits attempt own
      (alloc.vec.Vec.new (alloc.vec.Vec Std.U64))
  let i1 := alloc.vec.Vec.len others
  let tops1 ←
    sign.Step.top_loop1 { start := 0#usize, «end» := i1 } self share.group
      share.me share.own share.s1 share.s2 share.ring share.gamma share.tag
      share.tags share.sigmas share.origin share.keys layer limits own others
      tops
  let i2 := alloc.vec.Vec.len own
  let (out1, tops2) ←
    sign.Step.top_loop2 { start := 0#usize, «end» := i2 } share.group out own
      tops1
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes)) tops2
  ok out1

end serac
