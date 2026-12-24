-- Written by code/translate.sh from the crate pingo. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.PingoBound.Types
import Rust.PingoBound.Models
import Rust.Pingo.Models
import Rust.PingoBound.Funs.AllocSrcSlice
import Rust.PingoBound.Funs.CoreSrcArrayMod
import Rust.PingoBound.Funs.CoreSrcBorrow
import Rust.PingoBound.Funs.KeyBound
import Rust.PingoBound.Funs.LatentLate
import Rust.PingoBound.Funs.NamesBound
import Rust.PingoBound.Funs.NonceLate
import Rust.PingoBound.Funs.RelationLate
import Rust.PingoBound.Funs.RelationSealed
import Rust.PingoKeys.Models
import Rust.Std.Extra.SliceEnds
import Rust.Std.Extra.SwapRemove
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace pingo

variable [X : Keys]

/-- [pingo::session::bound::late::tag]:
    Source: 'glaze/shared/src/session/bound/late.rs' -/
def _root_.pingo.session.bound.late.tag
  (key1 : key.Key) (other : Std.Usize) (tr : Array Std.U8 64#usize)
  («from» : Std.Usize) («to» : Std.Usize) :
  Result (zeroize.Zeroizing (Array Std.U8 32#usize))
  := do
  let a := Array.repeat 32#usize 0#u8
  let out ←
    zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 32#usize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a
  let s ← lift (Array.to_slice (Array.make 2#usize [ «from», «to» ]))
  let input ← names.input tr s
  let a1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
      32#usize)) key1.pairs other
  let i ← key.Key.pair key1 other
  let s1 := alloc.vec.Vec.deref input
  let s2 ← stream.one (Rust.toStr "pingo/echo") a1 i s1
  let (a2, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) out
  let (s3, index_mut_back) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a2 ()
  let (_, s4) ← mldsa.keccak.Stream.squeeze s2 s3
  let a3 := index_mut_back s4
  ok (deref_mut_back a3)

/-- [pingo::session::bound::late::{pingo::session::bound::Pool}::tags]: loop body 0:
    Source: 'glaze/shared/src/session/bound/late.rs' -/
@[rust_loop_body]
def _root_.pingo.session.bound.late.Pool.tags_loop.body
  (ready : session.Ready) (a : alloc.sync.Arc key.Group)
  (v : alloc.vec.Vec Std.Usize) (i : Std.Usize) (s : seeds.Seeds)
  (v1 : alloc.vec.Vec (Array Std.U8 32#usize))
  (v2 : alloc.vec.Vec (Option key.Turn))
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (session.Ready × (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (ready, out))
  | some p =>
    if p != i
    then
      let i1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v
          i
      let i2 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v
          p
      let z ←
        session.bound.late.tag
          {
            group := a,
            set := v,
            place := i,
            seeds := s,
            pairs := v1,
            turns := v2
          } p ready.tr i1 i2
      let a1 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes)) z
      let s1 ←
        core.array.Array.index (core.ops.index.IndexSlice
          (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a1 ()
      let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s1
      ok (cont (iter1, out1))
    else ok (cont (iter1, out))

/-- [pingo::session::bound::late::{pingo::session::bound::Pool}::tags]: loop 0:
    Source: 'glaze/shared/src/session/bound/late.rs' -/
@[rust_loop]
def _root_.pingo.session.bound.late.Pool.tags_loop
  (iter : core.ops.range.Range Std.Usize) (ready : session.Ready)
  (a : alloc.sync.Arc key.Group) (v : alloc.vec.Vec Std.Usize) (i : Std.Usize)
  (s : seeds.Seeds) (v1 : alloc.vec.Vec (Array Std.U8 32#usize))
  (v2 : alloc.vec.Vec (Option key.Turn)) (out : alloc.vec.Vec Std.U8) :
  Result (session.Ready × (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, out1) => session.bound.late.Pool.tags_loop.body ready a v i s
      v1 v2 iter1 out1)
    (iter, out)

/-- [pingo::session::bound::late::{pingo::session::bound::Pool}::tags]:
    Source: 'glaze/shared/src/session/bound/late.rs' -/
def _root_.pingo.session.bound.late.Pool.tags
  (self : session.bound.Pool) :
  Result ((alloc.vec.Vec Std.U8) × session.bound.Pool)
  := do
  let key1 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.plain.key
  let i := alloc.vec.Vec.len key1.set
  let i1 ← 32#usize * i
  let out := alloc.vec.Vec.with_capacity Std.U8 i1
  match self.plain.stage with
  | session.Stage.Named _ _ =>
    let (s, s1) := core.mem.replace self.plain.stage session.Stage.Ended
    ok (out,
      { self with plain := { self.plain with stage := s1 }, waiting := (some s)
      })
  | session.Stage.Coins _ _ =>
    let (s, s1) := core.mem.replace self.plain.stage session.Stage.Ended
    ok (out,
      { self with plain := { self.plain with stage := s1 }, waiting := (some s)
      })
  | session.Stage.Rooted _ _ =>
    let (s, s1) := core.mem.replace self.plain.stage session.Stage.Ended
    ok (out,
      { self with plain := { self.plain with stage := s1 }, waiting := (some s)
      })
  | session.Stage.Tossed _ _ _ _ =>
    let (s, s1) := core.mem.replace self.plain.stage session.Stage.Ended
    ok (out,
      { self with plain := { self.plain with stage := s1 }, waiting := (some s)
      })
  | session.Stage.Ready r ready =>
    let i2 := alloc.vec.Vec.len key1.set
    let (ready1, out1) ←
      session.bound.late.Pool.tags_loop { start := 0#usize, «end» := i2 } ready
        key1.group key1.set key1.place key1.seeds key1.pairs key1.turns out
    let (s, s1) :=
      core.mem.replace (session.Stage.Ready r ready1) session.Stage.Ended
    ok (out1,
      { self with plain := { self.plain with stage := s1 }, waiting := (some s)
      })
  | session.Stage.Ended =>
    let (s, s1) := core.mem.replace session.Stage.Ended session.Stage.Ended
    ok (out,
      { self with plain := { self.plain with stage := s1 }, waiting := (some s)
      })

/-- [pingo::session::bound::{pingo::session::bound::Pool}::after]:
    Source: 'glaze/shared/src/session/bound.rs' -/
def _root_.pingo.session.bound.Pool.after
  {T : Type} (self : session.bound.Pool) (out : core.result.Result T Abort) :
  Result ((core.result.Result T Abort) × session.bound.Pool)
  := do
  match self.plain.stage with
  | session.Stage.Named _ _ => ok (out, self)
  | session.Stage.Coins _ _ => ok (out, self)
  | session.Stage.Rooted _ _ => ok (out, self)
  | session.Stage.Tossed _ _ _ _ => ok (out, self)
  | session.Stage.Ready _ _ => ok (out, self)
  | session.Stage.Ended =>
    let v ← alloc.vec.Vec.clear Global self.blocks
    ok (out, { self with blocks := v, waiting := none })

/-- [pingo::session::bound::equal]: loop body 0:
    Source: 'glaze/shared/src/session/bound.rs' -/
@[rust_loop_body]
def _root_.pingo.session.bound.equal_loop.body
  (a : Slice Std.U8) (b : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (d : Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U8) Std.U8)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done d)
  | some i =>
    let i1 ← Slice.index_usize a i
    let i2 ← Slice.index_usize b i
    let i3 ← lift (i1 ^^^ i2)
    let d1 ← lift (d ||| i3)
    ok (cont (iter1, d1))

/-- [pingo::session::bound::equal]: loop 0:
    Source: 'glaze/shared/src/session/bound.rs' -/
@[rust_loop]
def _root_.pingo.session.bound.equal_loop
  (iter : core.ops.range.Range Std.Usize) (a : Slice Std.U8) (b : Slice Std.U8)
  (d : Std.U8) :
  Result Std.U8
  := do
  loop
    (fun (iter1, d1) => session.bound.equal_loop.body a b iter1 d1)
    (iter, d)

/-- [pingo::session::bound::equal]:
    Source: 'glaze/shared/src/session/bound.rs' -/
def _root_.pingo.session.bound.equal
  (a : Slice Std.U8) (b : Slice Std.U8) : Result Std.U8 := do
  let i := Slice.len a
  let d ← session.bound.equal_loop { start := 0#usize, «end» := i } a b 0#u8
  let i1 ← lift (UScalar.cast .U32 d)
  let i2 ← core.hint.black_box i1
  let i3 ← lift (core.num.U32.wrapping_sub i2 1#u32)
  let i4 ← i3 >>> 8#i32
  ok (UScalar.cast .U8 i4)

/-- [pingo::session::bound::late::{pingo::session::bound::Pool}::echoed]: loop body 1:
    Source: 'glaze/shared/src/session/bound/late.rs' -/
@[rust_loop_body]
def _root_.pingo.session.bound.late.Pool.echoed_loop0_loop0.body
  (x : zeroize.Zeroizing (Array Std.U8 32#usize))
  (iter : core.ops.range.Range Std.Usize)
  (want : zeroize.Zeroizing (Array Std.U8 32#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (Array Std.U8 32#usize))) (zeroize.Zeroizing (Array Std.U8 32#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done want)
  | some i =>
    let a ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) x
    let i1 ← Array.index_usize a i
    let (a1, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) want
    let i2 ← Array.index_usize a1 i
    let i3 ← lift (i2 ^^^ i1)
    let a2 ← Array.update a1 i i3
    let z := deref_mut_back a2
    ok (cont (iter1, z))

/-- [pingo::session::bound::late::{pingo::session::bound::Pool}::echoed]: loop 1:
    Source: 'glaze/shared/src/session/bound/late.rs' -/
@[rust_loop]
def _root_.pingo.session.bound.late.Pool.echoed_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (want : zeroize.Zeroizing (Array Std.U8 32#usize))
  (x : zeroize.Zeroizing (Array Std.U8 32#usize)) :
  Result (zeroize.Zeroizing (Array Std.U8 32#usize))
  := do
  loop
    (fun (iter1, want1) => session.bound.late.Pool.echoed_loop0_loop0.body x
      iter1 want1)
    (iter, want)

/-- [pingo::session::bound::late::{pingo::session::bound::Pool}::echoed]: loop body 0:
    Source: 'glaze/shared/src/session/bound/late.rs' -/
@[rust_loop_body]
def _root_.pingo.session.bound.late.Pool.echoed_loop0.body
  (ready : session.Ready) (a : alloc.sync.Arc key.Group)
  (v : alloc.vec.Vec Std.Usize) (i : Std.Usize) (s : seeds.Seeds)
  (v1 : alloc.vec.Vec (Array Std.U8 32#usize))
  (v2 : alloc.vec.Vec (Option key.Turn))
  (iter : core.ops.range.Range Std.Usize)
  (want : zeroize.Zeroizing (Array Std.U8 32#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (Array Std.U8 32#usize))) (session.Ready × (zeroize.Zeroizing (Array Std.U8
    32#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (ready, want))
  | some p =>
    if p != i
    then
      let i1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v
          p
      let i2 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v
          i
      let x ←
        session.bound.late.tag
          {
            group := a,
            set := v,
            place := i,
            seeds := s,
            pairs := v1,
            turns := v2
          } p ready.tr i1 i2
      let want1 ←
        session.bound.late.Pool.echoed_loop0_loop0
          { start := 0#usize, «end» := 32#usize } want x
      ok (cont (iter1, want1))
    else ok (cont (iter1, want))

/-- [pingo::session::bound::late::{pingo::session::bound::Pool}::echoed]: loop 0:
    Source: 'glaze/shared/src/session/bound/late.rs' -/
@[rust_loop]
def _root_.pingo.session.bound.late.Pool.echoed_loop0
  (iter : core.ops.range.Range Std.Usize) (ready : session.Ready)
  (a : alloc.sync.Arc key.Group) (v : alloc.vec.Vec Std.Usize) (i : Std.Usize)
  (s : seeds.Seeds) (v1 : alloc.vec.Vec (Array Std.U8 32#usize))
  (v2 : alloc.vec.Vec (Option key.Turn))
  (want : zeroize.Zeroizing (Array Std.U8 32#usize)) :
  Result (session.Ready × (zeroize.Zeroizing (Array Std.U8 32#usize)))
  := do
  loop
    (fun (iter1, want1) => session.bound.late.Pool.echoed_loop0.body ready a v
      i s v1 v2 iter1 want1)
    (iter, want)

/-- [pingo::session::bound::late::{pingo::session::bound::Pool}::echoed]:
    Source: 'glaze/shared/src/session/bound/late.rs' -/
def _root_.pingo.session.bound.late.Pool.echoed
  (self : session.bound.Pool) (sum : Slice Std.U8) :
  Result ((core.result.Result Unit Abort) × session.bound.Pool)
  := do
  let (o, o1) := core.option.Option.take self.waiting
  let r ← core.option.Option.ok_or o Abort.Refused
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let key1 ←
      alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.plain.key
    match val with
    | session.Stage.Named _ _ =>
      ok (core.result.Result.Err Abort.Refused, { self with waiting := o1 })
    | session.Stage.Coins _ _ =>
      ok (core.result.Result.Err Abort.Refused, { self with waiting := o1 })
    | session.Stage.Rooted _ _ =>
      ok (core.result.Result.Err Abort.Refused, { self with waiting := o1 })
    | session.Stage.Tossed _ _ _ _ =>
      ok (core.result.Result.Err Abort.Refused, { self with waiting := o1 })
    | session.Stage.Ready r1 ready =>
      let i := Slice.len sum
      if i != 32#usize
      then
        ok (core.result.Result.Err Abort.Malformed,
          { self with waiting := o1 })
      else
        let a := Array.repeat 32#usize 0#u8
        let want ←
          zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 32#usize
            (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a
        let i1 := alloc.vec.Vec.len key1.set
        let (ready1, want1) ←
          session.bound.late.Pool.echoed_loop0
            { start := 0#usize, «end» := i1 } ready key1.group key1.set
            key1.place key1.seeds key1.pairs key1.turns want
        let a1 ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
            (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
            U8.Insts.ZeroizeDefaultIsZeroes)) want1
        let s ←
          core.array.Array.index (core.ops.index.IndexSlice
            (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a1 ()
        let i2 ← session.bound.equal s sum
        let i3 ← ct.open core.marker.CopyU8 i2
        if i3 = 0#u8
        then
          ok (core.result.Result.Err Abort.Test, { self with waiting := o1 })
        else
          ok (core.result.Result.Ok (),
            {
              self
                with
                plain :=
                  { self.plain with stage := (session.Stage.Ready r1 ready1) },
                waiting := o1
            })
    | session.Stage.Ended =>
      ok (core.result.Result.Err Abort.Refused, { self with waiting := o1 })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame Abort) residual
    ok (r1, { self with waiting := o1 })

/-- [pingo::session::bound::late::{pingo::session::bound::Pool}::echo]:
    Source: 'glaze/shared/src/session/bound/late.rs' -/
def _root_.pingo.session.bound.late.Pool.echo
  (self : session.bound.Pool) (sum : Slice Std.U8) :
  Result ((core.result.Result Unit Abort) × session.bound.Pool)
  := do
  let (out, self1) ←
    session.bound.late.Pool.echoed
      { self with plain := { self.plain with stage := session.Stage.Ended } }
      sum
  session.bound.Pool.after self1 out

/-- [pingo::session::bound::late::masked_leaf]: loop body 0:
    Source: 'glaze/shared/src/session/bound/late.rs' -/
@[rust_loop_body]
def _root_.pingo.session.bound.late.masked_leaf_loop.body
  (radii : Array Std.I64 16#usize) (mask : seeds.Known)
  (iter : core.ops.range.Range Std.Usize)
  (out : zeroize.Zeroizing (alloc.vec.Vec Std.I128)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec Std.I128))) (zeroize.Zeroizing (alloc.vec.Vec Std.I128)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some l =>
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        I128.Insts.ZeroizeDefaultIsZeroes)) out
    let i ← Array.index_usize radii l
    let i1 ← lift (IScalar.cast .I128 i)
    let i2 ← relation.late.RADII + l
    let i3 ← relation.late.centre i2
    let i4 ← i1 - i3
    let i5 ← relation.late.RADII + l
    let i6 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I128)
        mask.ints i5
    let i7 ← i4 + i6
    let v1 ← alloc.vec.Vec.push v i7
    let out1 := deref_mut_back v1
    ok (cont (iter1, out1))

/-- [pingo::session::bound::late::masked_leaf]: loop 0:
    Source: 'glaze/shared/src/session/bound/late.rs' -/
@[rust_loop]
def _root_.pingo.session.bound.late.masked_leaf_loop
  (iter : core.ops.range.Range Std.Usize) (radii : Array Std.I64 16#usize)
  (mask : seeds.Known) (out : zeroize.Zeroizing (alloc.vec.Vec Std.I128)) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.I128))
  := do
  loop
    (fun (iter1, out1) => session.bound.late.masked_leaf_loop.body radii mask
      iter1 out1)
    (iter, out)

/-- [pingo::session::bound::late::masked_leaf]:
    Source: 'glaze/shared/src/session/bound/late.rs' -/
def _root_.pingo.session.bound.late.masked_leaf
  (f : latent.Fixed) (radii : Array Std.I64 16#usize) (mask : seeds.Known) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.I128))
  := do
  let out ← session.masked_leaf f mask
  session.bound.late.masked_leaf_loop
    { start := 0#usize, «end» := params.SHELLS } radii mask out

/-- [pingo::session::bound::late::masked_all]: loop body 0:
    Source: 'glaze/shared/src/session/bound/late.rs' -/
@[rust_loop_body]
def _root_.pingo.session.bound.late.masked_all_loop.body
  (entries : Slice Std.I128) (early : seeds.Known) (late : seeds.Known)
  (iter : core.ops.range.Range Std.Usize)
  (out : zeroize.Zeroizing (alloc.vec.Vec Std.I128)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec Std.I128))) (zeroize.Zeroizing (alloc.vec.Vec Std.I128)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        I128.Insts.ZeroizeDefaultIsZeroes)) out
    let i1 ← Slice.index_usize entries i
    let i2 ← relation.late.centre i
    let i3 ← i1 - i2
    let i4 ← relation.late.LEAF
    if i < i4
    then
      let i5 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I128)
          early.ints i
      let i6 ← i3 + i5
      let v1 ← alloc.vec.Vec.push v i6
      let out1 := deref_mut_back v1
      ok (cont (iter1, out1))
    else
      let i5 ← relation.late.LEAF
      let i6 ← i - i5
      let i7 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I128)
          late.ints i6
      let i8 ← i3 + i7
      let v1 ← alloc.vec.Vec.push v i8
      let out1 := deref_mut_back v1
      ok (cont (iter1, out1))

/-- [pingo::session::bound::late::masked_all]: loop 0:
    Source: 'glaze/shared/src/session/bound/late.rs' -/
@[rust_loop]
def _root_.pingo.session.bound.late.masked_all_loop
  (iter : core.ops.range.Range Std.Usize) (entries : Slice Std.I128)
  (early : seeds.Known) (late : seeds.Known)
  (out : zeroize.Zeroizing (alloc.vec.Vec Std.I128)) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.I128))
  := do
  loop
    (fun (iter1, out1) => session.bound.late.masked_all_loop.body entries early
      late iter1 out1)
    (iter, out)

/-- [pingo::session::bound::late::masked_all]:
    Source: 'glaze/shared/src/session/bound/late.rs' -/
def _root_.pingo.session.bound.late.masked_all
  (entries : Slice Std.I128) (early : seeds.Known) (late : seeds.Known) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.I128))
  := do
  let i ← relation.late.ENTRIES
  let v := alloc.vec.Vec.with_capacity Std.I128 i
  let out ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket I128.Insts.ZeroizeDefaultIsZeroes)) v
  let i1 ← relation.late.ENTRIES
  session.bound.late.masked_all_loop { start := 0#usize, «end» := i1 } entries
    early late out

/-- [pingo::session::bound::late::early_points]:
    Source: 'glaze/shared/src/session/bound/late.rs' -/
def _root_.pingo.session.bound.late.early_points
  (key1 : key.Key) (pid : Array Std.U8 64#usize) (b : Std.Usize)
  (p : Std.Usize) :
  Result seeds.Points
  := do
  let i ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
      key1.set p
  let s ← lift (Array.to_slice (Array.make 2#usize [ b, i ]))
  let v ← names.input pid s
  let s1 := alloc.vec.Vec.deref v
  let a ← relation.late.SIZES
  let i1 ← relation.late.LEAF
  let s2 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) a { «end» := i1 }
  seeds.Seeds.points key1.seeds p session.EARLY s1 s2 0#usize

/-- [pingo::session::bound::late::ahead]: loop body 0:
    Source: 'glaze/shared/src/session/bound/late.rs' -/
@[rust_loop_body]
def _root_.pingo.session.bound.late.ahead_loop.body
  (b : Std.Usize) (a : alloc.sync.Arc key.Group) (v : alloc.vec.Vec Std.Usize)
  (i : Std.Usize) (s : seeds.Seeds)
  (v1 : alloc.vec.Vec (Array Std.U8 32#usize))
  (v2 : alloc.vec.Vec (Option key.Turn)) (a1 : Array Std.U8 64#usize)
  (actives : alloc.vec.Vec Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (v3 : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec field.Fe))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec (alloc.vec.Vec field.Fe)))) (alloc.vec.Vec (alloc.vec.Vec
    (alloc.vec.Vec field.Fe))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v3)
  | some a2 =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        actives a2
    let points ←
      if i1 != i
      then
        do
        let i2 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
            actives a2
        let p ←
          session.bound.late.early_points
            {
              group := a,
              set := v,
              place := i,
              seeds := s,
              pairs := v1,
              turns := v2
            } a1 b i2
        let (points1, _) ←
          core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault field.Fe)
            p.ints
        ok points1
      else ok (alloc.vec.Vec.new field.Fe)
    let (v4, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec (alloc.vec.Vec field.Fe))) v3 b
    let v5 ← alloc.vec.Vec.push v4 points
    let v6 := index_mut_back v5
    ok (cont (iter1, v6))

/-- [pingo::session::bound::late::ahead]: loop 0:
    Source: 'glaze/shared/src/session/bound/late.rs' -/
@[rust_loop]
def _root_.pingo.session.bound.late.ahead_loop
  (iter : core.ops.range.Range Std.Usize) (b : Std.Usize)
  (a : alloc.sync.Arc key.Group) (v : alloc.vec.Vec Std.Usize) (i : Std.Usize)
  (s : seeds.Seeds) (v1 : alloc.vec.Vec (Array Std.U8 32#usize))
  (v2 : alloc.vec.Vec (Option key.Turn)) (a1 : Array Std.U8 64#usize)
  (v3 : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec field.Fe)))
  (actives : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec field.Fe)))
  := do
  loop
    (fun (iter1, v4) => session.bound.late.ahead_loop.body b a v i s v1 v2 a1
      actives iter1 v4)
    (iter, v3)

/-- [pingo::session::bound::late::ahead]:
    Source: 'glaze/shared/src/session/bound/late.rs' -/
def _root_.pingo.session.bound.late.ahead
  (plain : session.Pool) (b : Std.Usize) :
  Result ((core.result.Result Unit Abort) × session.Pool)
  := do
  let key1 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global plain.key
  match plain.stage with
  | session.Stage.Named _ _ => ok (core.result.Result.Err Abort.Refused, plain)
  | session.Stage.Coins _ _ => ok (core.result.Result.Err Abort.Refused, plain)
  | session.Stage.Rooted _ _ =>
    ok (core.result.Result.Err Abort.Refused, plain)
  | session.Stage.Tossed _ _ _ _ =>
    ok (core.result.Result.Err Abort.Refused, plain)
  | session.Stage.Ready pool r =>
    let i := alloc.vec.Vec.len pool.blocks
    if b >= i
    then ok (core.result.Result.Err Abort.Refused, plain)
    else
      let b1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          session.Block) pool.blocks b
      let b2 : Bool ←
        match b1 with
        | session.Block.Idle => ok false
        | session.Block.Approved _ => ok false
        | session.Block.Rooted _ => ok false
        | session.Block.Committed _ _ => ok false
        | session.Block.Bound _ _ _ => ok false
        | session.Block.Scored _ _ _ _ => ok false
        | session.Block.Proved _ => ok false
        | session.Block.Used => ok true
      if b2
      then ok (core.result.Result.Err Abort.Refused, plain)
      else
        let v ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            (alloc.vec.Vec (alloc.vec.Vec field.Fe))) pool.ahead b
        let b3 ← alloc.vec.Vec.is_empty Global v
        if b3
        then
          let g ←
            alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global key1.group
          let g1 ←
            alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global key1.group
          let i1 ← params.Row.turns g1.d.row
          let i2 ← b % i1
          let actives ← params.Row.actives g.d.row i2
          let i3 := alloc.vec.Vec.len actives
          let v1 ←
            session.bound.late.ahead_loop { start := 0#usize, «end» := i3 } b
              key1.group key1.set key1.place key1.seeds key1.pairs key1.turns
              pool.pid pool.ahead actives
          ok (core.result.Result.Ok (),
            {
              plain
                with
                stage := (session.Stage.Ready { pool with ahead := v1 } r)
            })
        else ok (core.result.Result.Err Abort.Refused, plain)
  | session.Stage.Ended => ok (core.result.Result.Err Abort.Refused, plain)

/-- [pingo::session::bound::late::read_proofs]: loop body 0:
    Source: 'glaze/shared/src/session/bound/late.rs' -/
@[rust_loop_body]
def _root_.pingo.session.bound.late.read_proofs_loop.body
  (key1 : key.Key) (layout : engine.Layout) (call : session.Call)
  (actives : Slice Std.Usize) (own : Option session.Proved)
  (iter : core.ops.range.Range Std.Usize) (r : wire.Reader)
  (proofs : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × wire.Reader ×
    (alloc.vec.Vec (alloc.vec.Vec Std.U8))) ((core.result.Result (alloc.vec.Vec
    (alloc.vec.Vec Std.U8)) Abort) × wire.Reader))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok proofs, r))
  | some a =>
    let i ← Slice.index_usize actives a
    if i = key1.place
    then
      let i1 ← Slice.index_usize actives a
      let (r1, r2) ← session.listed_proof key1 layout call a i1 own r
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let proofs1 ← alloc.vec.Vec.push proofs val
        ok (cont (iter1, r2, proofs1))
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec (alloc.vec.Vec Std.U8)) (core.convert.FromSame
            Abort) residual
        ok (done (r3, r2))
    else
      let g ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global key1.group
      let i1 ← names.bound.proof_len g.d layout true
      let (r1, r2) ← wire.Reader.take r i1
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let val1 ← alloc.slice.Slice.to_vec core.clone.CloneU8 val
        let proofs1 ← alloc.vec.Vec.push proofs val1
        ok (cont (iter1, r2, proofs1))
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec (alloc.vec.Vec Std.U8)) (core.convert.FromSame
            Abort) residual
        ok (done (r3, r2))

/-- [pingo::session::bound::late::read_proofs]: loop 0:
    Source: 'glaze/shared/src/session/bound/late.rs' -/
@[rust_loop]
def _root_.pingo.session.bound.late.read_proofs_loop
  (iter : core.ops.range.Range Std.Usize) (key1 : key.Key)
  (layout : engine.Layout) (call : session.Call) (actives : Slice Std.Usize)
  (own : Option session.Proved) (r : wire.Reader)
  (proofs : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result ((core.result.Result (alloc.vec.Vec (alloc.vec.Vec Std.U8)) Abort) ×
    wire.Reader)
  := do
  loop
    (fun (iter1, r1, proofs1) => session.bound.late.read_proofs_loop.body key1
      layout call actives own iter1 r1 proofs1)
    (iter, r, proofs)

/-- [pingo::session::bound::late::read_proofs]:
    Source: 'glaze/shared/src/session/bound/late.rs' -/
def _root_.pingo.session.bound.late.read_proofs
  (key1 : key.Key) (layout : engine.Layout) (call : session.Call)
  (actives : Slice Std.Usize) (own : Option session.Proved) (r : wire.Reader) :
  Result ((core.result.Result (alloc.vec.Vec (alloc.vec.Vec Std.U8)) Abort) ×
    wire.Reader)
  := do
  let i := Slice.len actives
  let proofs := alloc.vec.Vec.with_capacity (alloc.vec.Vec Std.U8) i
  let i1 := Slice.len actives
  session.bound.late.read_proofs_loop { start := 0#usize, «end» := i1 } key1
    layout call actives own r proofs

/-- [pingo::session::bound::late::early_masks]:
    Source: 'glaze/shared/src/session/bound/late.rs' -/
def _root_.pingo.session.bound.late.early_masks
  (key1 : key.Key) (call : session.Call) (a : Std.Usize) (place : Std.Usize)
  (pid : Array Std.U8 64#usize) (masks : alloc.vec.Vec field.Fe) :
  Result (alloc.vec.Vec field.Fe)
  := do
  let v ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (alloc.vec.Vec.Insts.ZeroizeZeroize
      field.Fe.Insts.ZeroizeZeroize)) call.ahead
  let b ← alloc.vec.Vec.is_empty Global v
  if b
  then
    let p ← session.bound.late.early_points key1 pid call.b place
    let s := alloc.vec.Vec.deref p.ints
    alloc.vec.Vec.extend_from_slice field.Fe.Insts.CoreCloneClone masks s
  else
    let v1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (alloc.vec.Vec.Insts.ZeroizeZeroize
        field.Fe.Insts.ZeroizeZeroize)) call.ahead
    let v2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        field.Fe)) v1 a
    let s := alloc.vec.Vec.deref v2
    alloc.vec.Vec.extend_from_slice field.Fe.Insts.CoreCloneClone masks s

/-- [pingo::session::bound::late::check]:
    Source: 'glaze/shared/src/session/bound/late.rs' -/
def _root_.pingo.session.bound.late.check
  (key1 : key.Key) (layout : engine.Layout) (pool : session.Rooted)
  (ready : session.Ready) (call : session.Call) (a : Std.Usize)
  (bytes : Slice Std.U8) (sums : Array field.Fe 13#usize)
  (own : Option session.Proved) :
  Result (core.result.Result field.Fe Abort)
  := do
  let g ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global key1.group
  let i ← params.Row.turns g.d.row
  let turn ← call.b % i
  let v ← params.Row.actives g.d.row turn
  let place ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v a
  let r ← wire.Reader.new bytes
  let (r1, r2) ← wire.Reader.array 32#usize r
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i1 ← tree.depth layout.attempts
    let (r3, r4) ← session.arrays 64#usize r2 i1
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let a1 ← relation.late.SIZES
      let s ← lift (Array.to_slice a1)
      let i2 ← wire.masked_len s g.d.extra
      let (r5, r6) ← wire.Reader.take r4 i2
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r5
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        let a2 ← relation.late.SIZES
        let s1 ← lift (Array.to_slice a2)
        let r7 ← wire.unpack_masked val2 s1 g.d.extra
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r7
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue val3 =>
          let (r8, r9) ← session.read_folding r6
          let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r8
          match cf4 with
          | core.ops.control_flow.ControlFlow.Continue val4 =>
            let r10 ← wire.Reader.done r9
            let cf5 ← core.result.Result.Insts.CoreOpsTry.branch r10
            match cf5 with
            | core.ops.control_flow.ControlFlow.Continue _ =>
              let i3 ←
                alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                  Std.Usize) key1.set place
              let s2 ←
                lift (Array.to_slice (Array.make 2#usize [ call.b, i3 ]))
              let block ← names.input pool.pid s2
              let s3 := alloc.vec.Vec.deref block
              let i4 ← relation.late.LEAF
              let s4 ←
                alloc.vec.Vec.index
                  (core.slice.index.SliceIndexRangeToUsizeSlice Std.I128) val3
                  { «end» := i4 }
              let leaf ← names.leaf s3 call.k val s4
              let s5 := alloc.vec.Vec.deref block
              let s6 := alloc.vec.Vec.deref val1
              let a3 ← tree.root s5 leaf call.k s6
              let v1 ←
                alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                  (alloc.vec.Vec (Array Std.U8 64#usize))) ready.roots place
              let a4 ←
                alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                  (Array Std.U8 64#usize)) v1 call.b
              let rooted ←
                core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a3
                  a4
              if rooted
              then
                let s7 := alloc.vec.Vec.deref block
                let s8 ← lift (Array.to_slice call.hash)
                let «name» ← names.statement s7 call.ct call.k s8
                let v2 ←
                  alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                    (alloc.vec.Vec (alloc.vec.Vec field.Fe))) pool.kappa turn
                let kappa ←
                  alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                    (alloc.vec.Vec field.Fe)) v2 a
                let i5 ← relation.late.ENTRIES
                let v3 := alloc.vec.Vec.with_capacity field.Fe i5
                let masks ←
                  zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
                    field.Fe.Insts.ZeroizeZeroize) v3
                let sent ←
                  alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                    Std.U16) call.scores a
                match own with
                | none =>
                  let i6 ←
                    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                      Std.Usize) key1.set place
                  let twist ← latent.twist ready.tr call.b call.k i6
                  let b ← latent.Twist.void twist
                  if b
                  then ok (core.result.Result.Err Abort.Test)
                  else
                    let (v4, deref_mut_back) ←
                      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
                        (alloc.vec.Vec.Insts.ZeroizeZeroize
                        field.Fe.Insts.ZeroizeZeroize) masks
                    let v5 ←
                      session.bound.late.early_masks key1 call a place 
                        pool.pid v4
                    let i7 ←
                      alloc.vec.Vec.index
                        (core.slice.index.SliceIndexUsizeSlice Std.Usize)
                        key1.set place
                    let s9 ←
                      lift (Array.to_slice (Array.make 2#usize [ call.k, i7 ]))
                    let v6 ← names.input call.ct s9
                    let s10 := alloc.vec.Vec.deref v6
                    let a5 ← relation.late.SIZES
                    let i8 ← relation.late.LEAF
                    let s11 ←
                      core.array.Array.index (core.ops.index.IndexSlice
                        (core.slice.index.SliceIndexRangeFromUsizeSlice
                        Std.U8)) a5 { start := i8 }
                    let late ←
                      seeds.Seeds.points key1.seeds place session.LATE s10 s11
                        params.FOLD
                    let masks1 := deref_mut_back v5
                    let (v7, deref_mut_back1) ←
                      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
                        (alloc.vec.Vec.Insts.ZeroizeZeroize
                        field.Fe.Insts.ZeroizeZeroize) masks1
                    let s12 := alloc.vec.Vec.deref late.ints
                    let v8 ←
                      alloc.vec.Vec.extend_from_slice
                        field.Fe.Insts.CoreCloneClone v7 s12
                    let s13 := alloc.vec.Vec.deref «name»
                    let v9 ← latent.Twist.matrix twist
                    let s14 := alloc.vec.Vec.deref v9
                    let s15 := alloc.vec.Vec.deref val3
                    let masks2 := deref_mut_back1 v8
                    let v10 ←
                      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                        (alloc.vec.Vec.Insts.ZeroizeZeroize
                        field.Fe.Insts.ZeroizeZeroize) masks2
                    let s16 := alloc.vec.Vec.deref v10
                    let s17 := alloc.vec.Vec.deref late.fields
                    let s18 := alloc.vec.Vec.deref kappa
                    let f ←
                      relation.late.point g.d
                        {
                          «name» := s13,
                          c := call.c,
                          rotation := s14,
                          shift := twist.shift,
                          sent
                        } s15 val4 s16 s17 s18 sums
                    ok (core.result.Result.Ok f)
                | some p =>
                  if place = key1.place
                  then
                    let (v4, deref_mut_back) ←
                      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
                        (alloc.vec.Vec.Insts.ZeroizeZeroize
                        field.Fe.Insts.ZeroizeZeroize) masks
                    let s9 := alloc.vec.Vec.deref p.early.points.ints
                    let v5 ←
                      alloc.vec.Vec.extend_from_slice
                        field.Fe.Insts.CoreCloneClone v4 s9
                    let masks1 := deref_mut_back v5
                    let (v6, deref_mut_back1) ←
                      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
                        (alloc.vec.Vec.Insts.ZeroizeZeroize
                        field.Fe.Insts.ZeroizeZeroize) masks1
                    let s10 := alloc.vec.Vec.deref p.late.points.ints
                    let v7 ←
                      alloc.vec.Vec.extend_from_slice
                        field.Fe.Insts.CoreCloneClone v6 s10
                    let s11 := alloc.vec.Vec.deref «name»
                    let s12 := alloc.vec.Vec.deref p.matrix
                    let s13 := alloc.vec.Vec.deref val3
                    let masks2 := deref_mut_back1 v7
                    let v8 ←
                      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                        (alloc.vec.Vec.Insts.ZeroizeZeroize
                        field.Fe.Insts.ZeroizeZeroize) masks2
                    let s14 := alloc.vec.Vec.deref v8
                    let s15 := alloc.vec.Vec.deref p.late.points.fields
                    let s16 := alloc.vec.Vec.deref kappa
                    let f ←
                      relation.late.point g.d
                        {
                          «name» := s11,
                          c := call.c,
                          rotation := s12,
                          shift := p.shift,
                          sent
                        } s13 val4 s14 s15 s16 sums
                    ok (core.result.Result.Ok f)
                  else
                    let i6 ←
                      alloc.vec.Vec.index
                        (core.slice.index.SliceIndexUsizeSlice Std.Usize)
                        key1.set place
                    let twist ← latent.twist ready.tr call.b call.k i6
                    let b ← latent.Twist.void twist
                    if b
                    then ok (core.result.Result.Err Abort.Test)
                    else
                      let (v4, deref_mut_back) ←
                        zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
                          (alloc.vec.Vec.Insts.ZeroizeZeroize
                          field.Fe.Insts.ZeroizeZeroize) masks
                      let v5 ←
                        session.bound.late.early_masks key1 call a place
                          pool.pid v4
                      let i7 ←
                        alloc.vec.Vec.index
                          (core.slice.index.SliceIndexUsizeSlice Std.Usize)
                          key1.set place
                      let s9 ←
                        lift (Array.to_slice
                          (Array.make 2#usize [ call.k, i7 ]))
                      let v6 ← names.input call.ct s9
                      let s10 := alloc.vec.Vec.deref v6
                      let a5 ← relation.late.SIZES
                      let i8 ← relation.late.LEAF
                      let s11 ←
                        core.array.Array.index (core.ops.index.IndexSlice
                          (core.slice.index.SliceIndexRangeFromUsizeSlice
                          Std.U8)) a5 { start := i8 }
                      let late ←
                        seeds.Seeds.points key1.seeds place session.LATE s10
                          s11 params.FOLD
                      let masks1 := deref_mut_back v5
                      let (v7, deref_mut_back1) ←
                        zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
                          (alloc.vec.Vec.Insts.ZeroizeZeroize
                          field.Fe.Insts.ZeroizeZeroize) masks1
                      let s12 := alloc.vec.Vec.deref late.ints
                      let v8 ←
                        alloc.vec.Vec.extend_from_slice
                          field.Fe.Insts.CoreCloneClone v7 s12
                      let s13 := alloc.vec.Vec.deref «name»
                      let v9 ← latent.Twist.matrix twist
                      let s14 := alloc.vec.Vec.deref v9
                      let s15 := alloc.vec.Vec.deref val3
                      let masks2 := deref_mut_back1 v8
                      let v10 ←
                        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                          (alloc.vec.Vec.Insts.ZeroizeZeroize
                          field.Fe.Insts.ZeroizeZeroize) masks2
                      let s16 := alloc.vec.Vec.deref v10
                      let s17 := alloc.vec.Vec.deref late.fields
                      let s18 := alloc.vec.Vec.deref kappa
                      let f ←
                        relation.late.point g.d
                          {
                            «name» := s13,
                            c := call.c,
                            rotation := s14,
                            shift := twist.shift,
                            sent
                          } s15 val4 s16 s17 s18 sums
                      ok (core.result.Result.Ok f)
              else ok (core.result.Result.Err Abort.Test)
            | core.ops.control_flow.ControlFlow.Break residual =>
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                field.Fe (core.convert.FromSame Abort) residual
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              field.Fe (core.convert.FromSame Abort) residual
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            field.Fe (core.convert.FromSame Abort) residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          field.Fe (core.convert.FromSame Abort) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        field.Fe (core.convert.FromSame Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      field.Fe (core.convert.FromSame Abort) residual

/-- [pingo::session::bound::late::check_all]: loop body 0:
    Source: 'glaze/shared/src/session/bound/late.rs' -/
@[rust_loop_body]
def _root_.pingo.session.bound.late.check_all_loop.body
  (key1 : key.Key) (layout : engine.Layout) (pool : session.Rooted)
  (ready : session.Ready) (call : session.Call)
  (proofs : Slice (alloc.vec.Vec Std.U8)) (weights : Slice field.Fe)
  (sums : Slice (Array field.Fe 13#usize)) (own : Option session.Proved)
  (iter : core.ops.range.Range Std.Usize) (delta : field.Fe) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × field.Fe)
    ((core.result.Result Unit Abort) × field.Fe))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok (), delta))
  | some a =>
    let f ← Slice.index_usize weights a
    let v ← Slice.index_usize proofs a
    let s := alloc.vec.Vec.deref v
    let a1 ← Slice.index_usize sums a
    let r ← session.bound.late.check key1 layout pool ready call a s a1 own
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let f1 ← field.Fe.Insts.CoreOpsArithMulFeFe.mul f val
      let delta1 ← field.Fe.Insts.CoreOpsArithAddFeFe.add delta f1
      ok (cont (iter1, delta1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame Abort) residual
      ok (done (r1, delta))

/-- [pingo::session::bound::late::check_all]: loop 0:
    Source: 'glaze/shared/src/session/bound/late.rs' -/
@[rust_loop]
def _root_.pingo.session.bound.late.check_all_loop
  (iter : core.ops.range.Range Std.Usize) (key1 : key.Key)
  (layout : engine.Layout) (pool : session.Rooted) (ready : session.Ready)
  (call : session.Call) (proofs : Slice (alloc.vec.Vec Std.U8))
  (weights : Slice field.Fe) (sums : Slice (Array field.Fe 13#usize))
  (own : Option session.Proved) (delta : field.Fe) :
  Result ((core.result.Result Unit Abort) × field.Fe)
  := do
  loop
    (fun (iter1, delta1) => session.bound.late.check_all_loop.body key1 layout
      pool ready call proofs weights sums own iter1 delta1)
    (iter, delta)

/-- [pingo::session::bound::late::check_all]:
    Source: 'glaze/shared/src/session/bound/late.rs' -/
def _root_.pingo.session.bound.late.check_all
  (key1 : key.Key) (layout : engine.Layout) (pool : session.Rooted)
  (ready : session.Ready) (call : session.Call)
  (proofs : Slice (alloc.vec.Vec Std.U8)) (weights : Slice field.Fe)
  (sums : Slice (Array field.Fe 13#usize)) (own : Option session.Proved)
  (delta : field.Fe) :
  Result ((core.result.Result Unit Abort) × field.Fe)
  := do
  let i := Slice.len proofs
  session.bound.late.check_all_loop { start := 0#usize, «end» := i } key1
    layout pool ready call proofs weights sums own delta

/-- [pingo::session::bound::late::answer]: loop body 0:
    Source: 'glaze/shared/src/session/bound/late.rs' -/
@[rust_loop_body]
def _root_.pingo.session.bound.late.answer_loop0.body
  (delta : field.Fe) (locks : seeds.Locks) (weight : field.Fe)
  (iter : core.ops.range.Range Std.Usize)
  (parts : zeroize.Zeroizing (alloc.vec.Vec field.Fe)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec field.Fe))) (zeroize.Zeroizing (alloc.vec.Vec field.Fe)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done parts)
  | some m =>
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize field.Fe.Insts.ZeroizeZeroize)
        parts
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice field.Fe)
        locks.keys m
    let f1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice field.Fe)
        locks.blinds m
    let f2 ← field.Fe.Insts.CoreOpsArithMulFeFe.mul f1 delta
    let f3 ← field.Fe.Insts.CoreOpsArithAddFeFe.add f f2
    let f4 ← field.Fe.Insts.CoreOpsArithMulFeFe.mul weight f3
    let v1 ← alloc.vec.Vec.push v f4
    let parts1 := deref_mut_back v1
    ok (cont (iter1, parts1))

/-- [pingo::session::bound::late::answer]: loop 0:
    Source: 'glaze/shared/src/session/bound/late.rs' -/
@[rust_loop]
def _root_.pingo.session.bound.late.answer_loop0
  (iter : core.ops.range.Range Std.Usize) (delta : field.Fe)
  (locks : seeds.Locks) (weight : field.Fe)
  (parts : zeroize.Zeroizing (alloc.vec.Vec field.Fe)) :
  Result (zeroize.Zeroizing (alloc.vec.Vec field.Fe))
  := do
  loop
    (fun (iter1, parts1) => session.bound.late.answer_loop0.body delta locks
      weight iter1 parts1)
    (iter, parts)

/-- [pingo::session::bound::late::answer]: loop body 2:
    Source: 'glaze/shared/src/session/bound/late.rs' -/
@[rust_loop_body]
def _root_.pingo.session.bound.late.answer_loop1_loop0.body
  (i : Std.Usize) (other : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (parts : zeroize.Zeroizing (alloc.vec.Vec field.Fe))
  (s : mldsa.keccak.Stream) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec field.Fe)) × mldsa.keccak.Stream) (zeroize.Zeroizing
    (alloc.vec.Vec field.Fe)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done parts)
  | some m =>
    let (pad, s1) ← hash.field s
    let f ←
      if other > i
      then
        do
        let v ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
            (alloc.vec.Vec.Insts.ZeroizeZeroize field.Fe.Insts.ZeroizeZeroize)
            parts
        let f1 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice field.Fe)
            v m
        field.Fe.Insts.CoreOpsArithAddFeFe.add f1 pad
      else
        do
        let v ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
            (alloc.vec.Vec.Insts.ZeroizeZeroize field.Fe.Insts.ZeroizeZeroize)
            parts
        let f1 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice field.Fe)
            v m
        field.Fe.Insts.CoreOpsArithSubFeFe.sub f1 pad
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize field.Fe.Insts.ZeroizeZeroize)
        parts
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice field.Fe)
        v m
    let v1 := index_mut_back f
    let parts1 := deref_mut_back v1
    ok (cont (iter1, parts1, s1))

/-- [pingo::session::bound::late::answer]: loop 2:
    Source: 'glaze/shared/src/session/bound/late.rs' -/
@[rust_loop]
def _root_.pingo.session.bound.late.answer_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (parts : zeroize.Zeroizing (alloc.vec.Vec field.Fe)) (other : Std.Usize)
  (s : mldsa.keccak.Stream) :
  Result (zeroize.Zeroizing (alloc.vec.Vec field.Fe))
  := do
  loop
    (fun (iter1, parts1, s1) => session.bound.late.answer_loop1_loop0.body i
      other iter1 parts1 s1)
    (iter, parts, s)

/-- [pingo::session::bound::late::answer]: loop body 1:
    Source: 'glaze/shared/src/session/bound/late.rs' -/
@[rust_loop_body]
def _root_.pingo.session.bound.late.answer_loop1.body
  (a : alloc.sync.Arc key.Group) (v : alloc.vec.Vec Std.Usize) (i : Std.Usize)
  (s : seeds.Seeds) (v1 : alloc.vec.Vec (Array Std.U8 32#usize))
  (v2 : alloc.vec.Vec (Option key.Turn)) (vw : Array Std.U8 64#usize)
  (keepers : Slice Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (parts : zeroize.Zeroizing (alloc.vec.Vec field.Fe)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec field.Fe))) (zeroize.Zeroizing (alloc.vec.Vec field.Fe)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done parts)
  | some other =>
    if other != i
    then
      let a1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
          Std.U8 32#usize)) v1 other
      let i1 ←
        key.Key.pair
          {
            group := a,
            set := v,
            place := i,
            seeds := s,
            pairs := v1,
            turns := v2
          } other
      let s1 ← lift (Array.to_slice vw)
      let s2 ← stream.one (Rust.toStr "pingo/pad") a1 i1 s1
      let i2 := Slice.len keepers
      let parts1 ←
        session.bound.late.answer_loop1_loop0 { start := 0#usize, «end» := i2 }
          i parts other s2
      ok (cont (iter1, parts1))
    else ok (cont (iter1, parts))

/-- [pingo::session::bound::late::answer]: loop 1:
    Source: 'glaze/shared/src/session/bound/late.rs' -/
@[rust_loop]
def _root_.pingo.session.bound.late.answer_loop1
  (iter : core.ops.range.Range Std.Usize) (a : alloc.sync.Arc key.Group)
  (v : alloc.vec.Vec Std.Usize) (i : Std.Usize) (s : seeds.Seeds)
  (v1 : alloc.vec.Vec (Array Std.U8 32#usize))
  (v2 : alloc.vec.Vec (Option key.Turn)) (vw : Array Std.U8 64#usize)
  (keepers : Slice Std.Usize)
  (parts : zeroize.Zeroizing (alloc.vec.Vec field.Fe)) :
  Result (zeroize.Zeroizing (alloc.vec.Vec field.Fe))
  := do
  loop
    (fun (iter1, parts1) => session.bound.late.answer_loop1.body a v i s v1 v2
      vw keepers iter1 parts1)
    (iter, parts)

/-- [pingo::session::bound::late::answer]: loop body 3:
    Source: 'glaze/shared/src/session/bound/late.rs' -/
@[rust_loop_body]
def _root_.pingo.session.bound.late.answer_loop2.body
  (parts : zeroize.Zeroizing (alloc.vec.Vec field.Fe))
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some m =>
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize field.Fe.Insts.ZeroizeZeroize)
        parts
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice field.Fe) v m
    let a ← field.Fe.encode f
    let s ← lift (Array.to_slice a)
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
    ok (cont (iter1, out1))

/-- [pingo::session::bound::late::answer]: loop 3:
    Source: 'glaze/shared/src/session/bound/late.rs' -/
@[rust_loop]
def _root_.pingo.session.bound.late.answer_loop2
  (iter : core.ops.range.Range Std.Usize)
  (parts : zeroize.Zeroizing (alloc.vec.Vec field.Fe))
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => session.bound.late.answer_loop2.body parts iter1
      out1)
    (iter, out)

/-- [pingo::session::bound::late::answer]: loop body 4:
    Source: 'glaze/shared/src/session/bound/late.rs' -/
@[rust_loop_body]
def _root_.pingo.session.bound.late.answer_loop3.body
  (delta : field.Fe) (locks : seeds.Locks) (weight : field.Fe)
  (iter : core.ops.range.Range Std.Usize)
  (parts : zeroize.Zeroizing (alloc.vec.Vec field.Fe)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec field.Fe))) (seeds.Locks × (zeroize.Zeroizing (alloc.vec.Vec
    field.Fe))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (locks, parts))
  | some m =>
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize field.Fe.Insts.ZeroizeZeroize)
        parts
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice field.Fe)
        locks.keys m
    let f1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice field.Fe)
        locks.blinds m
    let f2 ← field.Fe.Insts.CoreOpsArithMulFeFe.mul f1 delta
    let f3 ← field.Fe.Insts.CoreOpsArithAddFeFe.add f f2
    let f4 ← field.Fe.Insts.CoreOpsArithMulFeFe.mul weight f3
    let v1 ← alloc.vec.Vec.push v f4
    let parts1 := deref_mut_back v1
    ok (cont (iter1, parts1))

/-- [pingo::session::bound::late::answer]: loop 4:
    Source: 'glaze/shared/src/session/bound/late.rs' -/
@[rust_loop]
def _root_.pingo.session.bound.late.answer_loop3
  (iter : core.ops.range.Range Std.Usize) (delta : field.Fe)
  (locks : seeds.Locks) (weight : field.Fe)
  (parts : zeroize.Zeroizing (alloc.vec.Vec field.Fe)) :
  Result (seeds.Locks × (zeroize.Zeroizing (alloc.vec.Vec field.Fe)))
  := do
  loop
    (fun (iter1, parts1) => session.bound.late.answer_loop3.body delta locks
      weight iter1 parts1)
    (iter, parts)

/-- [pingo::session::bound::late::answer]: loop body 6:
    Source: 'glaze/shared/src/session/bound/late.rs' -/
@[rust_loop_body]
def _root_.pingo.session.bound.late.answer_loop4_loop0.body
  (i : Std.Usize) (other : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (parts : zeroize.Zeroizing (alloc.vec.Vec field.Fe))
  (s : mldsa.keccak.Stream) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec field.Fe)) × mldsa.keccak.Stream) (zeroize.Zeroizing
    (alloc.vec.Vec field.Fe)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done parts)
  | some m =>
    let (pad, s1) ← hash.field s
    let f ←
      if other > i
      then
        do
        let v ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
            (alloc.vec.Vec.Insts.ZeroizeZeroize field.Fe.Insts.ZeroizeZeroize)
            parts
        let f1 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice field.Fe)
            v m
        field.Fe.Insts.CoreOpsArithAddFeFe.add f1 pad
      else
        do
        let v ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
            (alloc.vec.Vec.Insts.ZeroizeZeroize field.Fe.Insts.ZeroizeZeroize)
            parts
        let f1 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice field.Fe)
            v m
        field.Fe.Insts.CoreOpsArithSubFeFe.sub f1 pad
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize field.Fe.Insts.ZeroizeZeroize)
        parts
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice field.Fe)
        v m
    let v1 := index_mut_back f
    let parts1 := deref_mut_back v1
    ok (cont (iter1, parts1, s1))

/-- [pingo::session::bound::late::answer]: loop 6:
    Source: 'glaze/shared/src/session/bound/late.rs' -/
@[rust_loop]
def _root_.pingo.session.bound.late.answer_loop4_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (parts : zeroize.Zeroizing (alloc.vec.Vec field.Fe)) (other : Std.Usize)
  (s : mldsa.keccak.Stream) :
  Result (zeroize.Zeroizing (alloc.vec.Vec field.Fe))
  := do
  loop
    (fun (iter1, parts1, s1) => session.bound.late.answer_loop4_loop0.body i
      other iter1 parts1 s1)
    (iter, parts, s)

/-- [pingo::session::bound::late::answer]: loop body 5:
    Source: 'glaze/shared/src/session/bound/late.rs' -/
@[rust_loop_body]
def _root_.pingo.session.bound.late.answer_loop4.body
  (a : alloc.sync.Arc key.Group) (v : alloc.vec.Vec Std.Usize) (i : Std.Usize)
  (s : seeds.Seeds) (v1 : alloc.vec.Vec (Array Std.U8 32#usize))
  (v2 : alloc.vec.Vec (Option key.Turn)) (vw : Array Std.U8 64#usize)
  (keepers : Slice Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (parts : zeroize.Zeroizing (alloc.vec.Vec field.Fe)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec field.Fe))) (zeroize.Zeroizing (alloc.vec.Vec field.Fe)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done parts)
  | some other =>
    if other != i
    then
      let a1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
          Std.U8 32#usize)) v1 other
      let i1 ←
        key.Key.pair
          {
            group := a,
            set := v,
            place := i,
            seeds := s,
            pairs := v1,
            turns := v2
          } other
      let s1 ← lift (Array.to_slice vw)
      let s2 ← stream.one (Rust.toStr "pingo/pad") a1 i1 s1
      let i2 := Slice.len keepers
      let parts1 ←
        session.bound.late.answer_loop4_loop0 { start := 0#usize, «end» := i2 }
          i parts other s2
      ok (cont (iter1, parts1))
    else ok (cont (iter1, parts))

/-- [pingo::session::bound::late::answer]: loop 5:
    Source: 'glaze/shared/src/session/bound/late.rs' -/
@[rust_loop]
def _root_.pingo.session.bound.late.answer_loop4
  (iter : core.ops.range.Range Std.Usize) (a : alloc.sync.Arc key.Group)
  (v : alloc.vec.Vec Std.Usize) (i : Std.Usize) (s : seeds.Seeds)
  (v1 : alloc.vec.Vec (Array Std.U8 32#usize))
  (v2 : alloc.vec.Vec (Option key.Turn)) (vw : Array Std.U8 64#usize)
  (keepers : Slice Std.Usize)
  (parts : zeroize.Zeroizing (alloc.vec.Vec field.Fe)) :
  Result (zeroize.Zeroizing (alloc.vec.Vec field.Fe))
  := do
  loop
    (fun (iter1, parts1) => session.bound.late.answer_loop4.body a v i s v1 v2
      vw keepers iter1 parts1)
    (iter, parts)

/-- [pingo::session::bound::late::answer]: loop body 7:
    Source: 'glaze/shared/src/session/bound/late.rs' -/
@[rust_loop_body]
def _root_.pingo.session.bound.late.answer_loop5.body
  (parts : zeroize.Zeroizing (alloc.vec.Vec field.Fe))
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some m =>
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize field.Fe.Insts.ZeroizeZeroize)
        parts
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice field.Fe) v m
    let a ← field.Fe.encode f
    let s ← lift (Array.to_slice a)
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
    ok (cont (iter1, out1))

/-- [pingo::session::bound::late::answer]: loop 7:
    Source: 'glaze/shared/src/session/bound/late.rs' -/
@[rust_loop]
def _root_.pingo.session.bound.late.answer_loop5
  (iter : core.ops.range.Range Std.Usize)
  (parts : zeroize.Zeroizing (alloc.vec.Vec field.Fe))
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => session.bound.late.answer_loop5.body parts iter1
      out1)
    (iter, out)

/-- [pingo::session::bound::late::answer]:
    Source: 'glaze/shared/src/session/bound/late.rs' -/
def _root_.pingo.session.bound.late.answer
  (plain : session.Pool) (request : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) Abort) × session.Pool)
  := do
  let key1 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global plain.key
  match plain.stage with
  | session.Stage.Named _ _ => ok (core.result.Result.Err Abort.Refused, plain)
  | session.Stage.Coins _ _ => ok (core.result.Result.Err Abort.Refused, plain)
  | session.Stage.Rooted _ _ =>
    ok (core.result.Result.Err Abort.Refused, plain)
  | session.Stage.Tossed _ _ _ _ =>
    ok (core.result.Result.Err Abort.Refused, plain)
  | session.Stage.Ready pool ready =>
    let r ← wire.Reader.new request
    let (r1, pool1, r2) ← session.take pool r
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let (b, block) := val
      match block with
      | session.Block.Idle =>
        ok (core.result.Result.Err Abort.Refused,
          { plain with stage := (session.Stage.Ready pool1 ready) })
      | session.Block.Approved ct1 =>
        let g ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global key1.group
        let (r3, r4) ← session.attempt r2 plain.layout
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue val1 =>
          let (r5, r6) ← wire.Reader.array 48#usize r4
          let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r5
          match cf2 with
          | core.ops.control_flow.ControlFlow.Continue val2 =>
            let s ← lift (Array.to_slice val2)
            let (_, a) ← names.challenge s
            let (r7, r8) ← session.scores r6 g.d.row.active
            let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r7
            match cf3 with
            | core.ops.control_flow.ControlFlow.Continue val3 =>
              let (v, index_mut_back) ←
                alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
                  (alloc.vec.Vec (alloc.vec.Vec field.Fe))) pool1.ahead b
              let (v1, v2) ←
                core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault
                  (alloc.vec.Vec field.Fe)) v
              let z ←
                zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
                  (alloc.vec.Vec.Insts.ZeroizeZeroize
                  field.Fe.Insts.ZeroizeZeroize)) v1
              let i ← params.Row.turns g.d.row
              let i1 ← b % i
              let actives ← params.Row.actives g.d.row i1
              let s1 := alloc.vec.Vec.deref actives
              let (r9, r10) ←
                session.bound.late.read_proofs key1 plain.layout
                  {
                    b,
                    k := val1,
                    ct := ct1,
                    hash := val2,
                    c := a,
                    scores := val3,
                    ahead := z
                  } s1 none r8
              let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r9
              match cf4 with
              | core.ops.control_flow.ControlFlow.Continue val4 =>
                let r11 ← wire.Reader.done r10
                let cf5 ← core.result.Result.Insts.CoreOpsTry.branch r11
                match cf5 with
                | core.ops.control_flow.ControlFlow.Continue _ =>
                  let i2 ← b * plain.layout.attempts
                  let i3 ← i2 + val1
                  let i4 ←
                    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                      Std.U16) pool1.coins.masked i3
                  let s2 := alloc.vec.Vec.deref val3
                  let b1 ← names.passes g.d i4 s2
                  if b1
                  then
                    let i5 ← 4#usize + names.HASH
                    let i6 := alloc.vec.Vec.len actives
                    let i7 ← 2#usize * i6
                    let i8 ← i5 + i7
                    let s3 ←
                      core.slice.index.Slice.index
                        (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
                        request { start := 2#usize, «end» := i8 }
                    let s4 := alloc.vec.Vec.deref val4
                    let (vw, weights) ← names.view ct1 s3 s4
                    let s5 ← lift (Array.to_slice (Array.make 1#usize [ b ]))
                    let v3 ← names.input pool1.pid s5
                    let s6 := alloc.vec.Vec.deref v3
                    let s7 := alloc.vec.Vec.deref actives
                    let v4 ← seeds.Seeds.bit_points key1.seeds s6 s7 val1
                    let sums ←
                      zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
                        (Array.Insts.ZeroizeZeroize 13#usize
                        field.Fe.Insts.ZeroizeZeroize)) v4
                    let v5 := index_mut_back v2
                    let s8 := alloc.vec.Vec.deref val4
                    let s9 := alloc.vec.Vec.deref weights
                    let v6 ←
                      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                        (alloc.vec.Vec.Insts.ZeroizeZeroize
                        (Array.Insts.ZeroizeZeroize 13#usize
                        field.Fe.Insts.ZeroizeZeroize)) sums
                    let s10 := alloc.vec.Vec.deref v6
                    let (r12, delta) ←
                      session.bound.late.check_all key1 plain.layout
                        { pool1 with ahead := v5 } ready
                        {
                          b,
                          k := val1,
                          ct := ct1,
                          hash := val2,
                          c := a,
                          scores := val3,
                          ahead := z
                        } s8 s9 s10 none field.Fe.ZERO
                    let cf6 ← core.result.Result.Insts.CoreOpsTry.branch r12
                    match cf6 with
                    | core.ops.control_flow.ControlFlow.Continue _ =>
                      let i9 ← g.d.row.f + 1#usize
                      let keepers ←
                        alloc.vec.Vec.index
                          (core.slice.index.SliceIndexRangeToUsizeSlice
                          Std.Usize) actives { «end» := i9 }
                      let locks ← seeds.Seeds.locks key1.seeds vw keepers
                      let v7 ← seeds.lagrange g.d.row.t
                      let weight ←
                        alloc.vec.Vec.index
                          (core.slice.index.SliceIndexUsizeSlice field.Fe) v7
                          key1.place
                      let i10 := Slice.len keepers
                      let v8 := alloc.vec.Vec.with_capacity field.Fe i10
                      let parts ←
                        zeroize.Zeroizing.new
                          (alloc.vec.Vec.Insts.ZeroizeZeroize
                          field.Fe.Insts.ZeroizeZeroize) v8
                      let i11 := Slice.len keepers
                      let parts1 ←
                        session.bound.late.answer_loop0
                          { start := 0#usize, «end» := i11 } delta locks weight
                          parts
                      let _ ← field.Fe.Insts.ZeroizeZeroize.zeroize delta
                      let parts2 ←
                        session.bound.late.answer_loop1
                          { start := 0#usize, «end» := g.d.row.t } key1.group
                          key1.set key1.place key1.seeds key1.pairs key1.turns
                          vw keepers parts1
                      let i12 := Slice.len keepers
                      let i13 ← 32#usize * i12
                      let i14 ← names.RESPONSE
                      let i15 ← i13 + i14
                      let out := alloc.vec.Vec.with_capacity Std.U8 i15
                      let i16 := Slice.len keepers
                      let out1 ←
                        session.bound.late.answer_loop2
                          { start := 0#usize, «end» := i16 } parts2 out
                      ok (core.result.Result.Ok out1,
                        {
                          plain
                            with
                            stage :=
                              (session.Stage.Ready
                                { pool1 with ahead := v5 }
                                ready)
                        })
                    | core.ops.control_flow.ControlFlow.Break residual =>
                      let r13 ←
                        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                          (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort)
                          residual
                      ok (r13,
                        {
                          plain
                            with
                            stage :=
                              (session.Stage.Ready
                                { pool1 with ahead := v5 }
                                ready)
                        })
                  else
                    let v3 := index_mut_back v2
                    ok (core.result.Result.Err Abort.Refused,
                      {
                        plain
                          with
                          stage :=
                            (session.Stage.Ready
                              { pool1 with ahead := v3 }
                              ready)
                      })
                | core.ops.control_flow.ControlFlow.Break residual =>
                  let r12 ←
                    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                      (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort)
                      residual
                  let v3 := index_mut_back v2
                  ok (r12,
                    {
                      plain
                        with
                        stage :=
                          (session.Stage.Ready
                            { pool1 with ahead := v3 }
                            ready)
                    })
              | core.ops.control_flow.ControlFlow.Break residual =>
                let r11 ←
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                    (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort)
                    residual
                let v3 := index_mut_back v2
                ok (r11,
                  {
                    plain
                      with
                      stage :=
                        (session.Stage.Ready { pool1 with ahead := v3 } ready)
                  })
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r9 ←
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
              ok (r9,
                { plain with stage := (session.Stage.Ready pool1 ready) })
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r7 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
            ok (r7, { plain with stage := (session.Stage.Ready pool1 ready) })
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r5 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
          ok (r5, { plain with stage := (session.Stage.Ready pool1 ready) })
      | session.Block.Rooted _ =>
        ok (core.result.Result.Err Abort.Refused,
          { plain with stage := (session.Stage.Ready pool1 ready) })
      | session.Block.Committed _ _ =>
        ok (core.result.Result.Err Abort.Refused,
          { plain with stage := (session.Stage.Ready pool1 ready) })
      | session.Block.Bound _ _ _ =>
        ok (core.result.Result.Err Abort.Refused,
          { plain with stage := (session.Stage.Ready pool1 ready) })
      | session.Block.Scored _ _ _ _ =>
        ok (core.result.Result.Err Abort.Refused,
          { plain with stage := (session.Stage.Ready pool1 ready) })
      | session.Block.Proved p =>
        let g ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global key1.group
        let (r3, r4) ← session.attempt r2 plain.layout
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue val1 =>
          let (r5, r6) ← wire.Reader.array 48#usize r4
          let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r5
          match cf2 with
          | core.ops.control_flow.ControlFlow.Continue val2 =>
            let s ← lift (Array.to_slice val2)
            let (_, a) ← names.challenge s
            let (r7, r8) ← session.scores r6 g.d.row.active
            let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r7
            match cf3 with
            | core.ops.control_flow.ControlFlow.Continue val3 =>
              let (v, index_mut_back) ←
                alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
                  (alloc.vec.Vec (alloc.vec.Vec field.Fe))) pool1.ahead b
              let (v1, v2) ←
                core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault
                  (alloc.vec.Vec field.Fe)) v
              let z ←
                zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
                  (alloc.vec.Vec.Insts.ZeroizeZeroize
                  field.Fe.Insts.ZeroizeZeroize)) v1
              let i ← params.Row.turns g.d.row
              let i1 ← b % i
              let actives ← params.Row.actives g.d.row i1
              let s1 := alloc.vec.Vec.deref actives
              let (r9, r10) ←
                session.bound.late.read_proofs key1 plain.layout
                  {
                    b,
                    k := val1,
                    ct := p.ct,
                    hash := val2,
                    c := a,
                    scores := val3,
                    ahead := z
                  } s1 (some p) r8
              let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r9
              match cf4 with
              | core.ops.control_flow.ControlFlow.Continue val4 =>
                let r11 ← wire.Reader.done r10
                let cf5 ← core.result.Result.Insts.CoreOpsTry.branch r11
                match cf5 with
                | core.ops.control_flow.ControlFlow.Continue _ =>
                  let i2 ← b * plain.layout.attempts
                  let i3 ← i2 + val1
                  let i4 ←
                    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                      Std.U16) pool1.coins.masked i3
                  let s2 := alloc.vec.Vec.deref val3
                  let b1 ← names.passes g.d i4 s2
                  if b1
                  then
                    let i5 ← 4#usize + names.HASH
                    let i6 := alloc.vec.Vec.len actives
                    let i7 ← 2#usize * i6
                    let i8 ← i5 + i7
                    let s3 ←
                      core.slice.index.Slice.index
                        (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
                        request { start := 2#usize, «end» := i8 }
                    let s4 := alloc.vec.Vec.deref val4
                    let (vw, weights) ← names.view p.ct s3 s4
                    let s5 ← lift (Array.to_slice (Array.make 1#usize [ b ]))
                    let v3 ← names.input pool1.pid s5
                    let s6 := alloc.vec.Vec.deref v3
                    let s7 := alloc.vec.Vec.deref actives
                    let v4 ← seeds.Seeds.bit_points key1.seeds s6 s7 val1
                    let sums ←
                      zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
                        (Array.Insts.ZeroizeZeroize 13#usize
                        field.Fe.Insts.ZeroizeZeroize)) v4
                    let v5 := index_mut_back v2
                    let s8 := alloc.vec.Vec.deref val4
                    let s9 := alloc.vec.Vec.deref weights
                    let v6 ←
                      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                        (alloc.vec.Vec.Insts.ZeroizeZeroize
                        (Array.Insts.ZeroizeZeroize 13#usize
                        field.Fe.Insts.ZeroizeZeroize)) sums
                    let s10 := alloc.vec.Vec.deref v6
                    let (r12, delta) ←
                      session.bound.late.check_all key1 plain.layout
                        { pool1 with ahead := v5 } ready
                        {
                          b,
                          k := val1,
                          ct := p.ct,
                          hash := val2,
                          c := a,
                          scores := val3,
                          ahead := z
                        } s8 s9 s10 (some p) field.Fe.ZERO
                    let cf6 ← core.result.Result.Insts.CoreOpsTry.branch r12
                    match cf6 with
                    | core.ops.control_flow.ControlFlow.Continue _ =>
                      let i9 ← g.d.row.f + 1#usize
                      let keepers ←
                        alloc.vec.Vec.index
                          (core.slice.index.SliceIndexRangeToUsizeSlice
                          Std.Usize) actives { «end» := i9 }
                      let locks ← seeds.Seeds.locks key1.seeds vw keepers
                      let v7 ← seeds.lagrange g.d.row.t
                      let weight ←
                        alloc.vec.Vec.index
                          (core.slice.index.SliceIndexUsizeSlice field.Fe) v7
                          key1.place
                      let i10 := Slice.len keepers
                      let v8 := alloc.vec.Vec.with_capacity field.Fe i10
                      let parts ←
                        zeroize.Zeroizing.new
                          (alloc.vec.Vec.Insts.ZeroizeZeroize
                          field.Fe.Insts.ZeroizeZeroize) v8
                      let i11 := Slice.len keepers
                      let (locks1, parts1) ←
                        session.bound.late.answer_loop3
                          { start := 0#usize, «end» := i11 } delta locks weight
                          parts
                      let _ ← field.Fe.Insts.ZeroizeZeroize.zeroize delta
                      let parts2 ←
                        session.bound.late.answer_loop4
                          { start := 0#usize, «end» := g.d.row.t } key1.group
                          key1.set key1.place key1.seeds key1.pairs key1.turns
                          vw keepers parts1
                      let i12 := Slice.len keepers
                      let i13 ← 32#usize * i12
                      let i14 ← names.RESPONSE
                      let i15 ← i13 + i14
                      let out := alloc.vec.Vec.with_capacity Std.U8 i15
                      let i16 := Slice.len keepers
                      let out1 ←
                        session.bound.late.answer_loop5
                          { start := 0#usize, «end» := i16 } parts2 out
                      let (r13, out2) ←
                        session.respond key1
                          {
                            b,
                            k := val1,
                            ct := p.ct,
                            hash := val2,
                            c := a,
                            scores := val3,
                            ahead := z
                          } p vw locks1.own out1
                      let cf7 ← core.result.Result.Insts.CoreOpsTry.branch r13
                      match cf7 with
                      | core.ops.control_flow.ControlFlow.Continue _ =>
                        ok (core.result.Result.Ok out2,
                          {
                            plain
                              with
                              stage :=
                                (session.Stage.Ready
                                  { pool1 with ahead := v5 }
                                  ready)
                          })
                      | core.ops.control_flow.ControlFlow.Break residual =>
                        let r14 ←
                          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                            (alloc.vec.Vec Std.U8) (core.convert.FromSame
                            Abort) residual
                        ok (r14,
                          {
                            plain
                              with
                              stage :=
                                (session.Stage.Ready
                                  { pool1 with ahead := v5 }
                                  ready)
                          })
                    | core.ops.control_flow.ControlFlow.Break residual =>
                      let r13 ←
                        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                          (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort)
                          residual
                      ok (r13,
                        {
                          plain
                            with
                            stage :=
                              (session.Stage.Ready
                                { pool1 with ahead := v5 }
                                ready)
                        })
                  else
                    let v3 := index_mut_back v2
                    ok (core.result.Result.Err Abort.Refused,
                      {
                        plain
                          with
                          stage :=
                            (session.Stage.Ready
                              { pool1 with ahead := v3 }
                              ready)
                      })
                | core.ops.control_flow.ControlFlow.Break residual =>
                  let r12 ←
                    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                      (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort)
                      residual
                  let v3 := index_mut_back v2
                  ok (r12,
                    {
                      plain
                        with
                        stage :=
                          (session.Stage.Ready
                            { pool1 with ahead := v3 }
                            ready)
                    })
              | core.ops.control_flow.ControlFlow.Break residual =>
                let r11 ←
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                    (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort)
                    residual
                let v3 := index_mut_back v2
                ok (r11,
                  {
                    plain
                      with
                      stage :=
                        (session.Stage.Ready { pool1 with ahead := v3 } ready)
                  })
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r9 ←
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
              ok (r9,
                { plain with stage := (session.Stage.Ready pool1 ready) })
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r7 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
            ok (r7, { plain with stage := (session.Stage.Ready pool1 ready) })
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r5 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
          ok (r5, { plain with stage := (session.Stage.Ready pool1 ready) })
      | session.Block.Used =>
        ok (core.result.Result.Err Abort.Refused,
          { plain with stage := (session.Stage.Ready pool1 ready) })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r3 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
      ok (r3, { plain with stage := (session.Stage.Ready pool1 ready) })
  | session.Stage.Ended => ok (core.result.Result.Err Abort.Refused, plain)

/-- [pingo::session::bound::{impl zeroize::Zeroize for pingo::session::bound::Block}::zeroize]:
    Source: 'glaze/shared/src/session/bound.rs' -/
def _root_.pingo.session.bound.Block.Insts.ZeroizeZeroize.zeroize
  (self : session.bound.Block) : Result session.bound.Block := do
  ok session.bound.Block.Used

/-- Trait implementation: [pingo::session::bound::{impl zeroize::Zeroize for pingo::session::bound::Block}]
    Source: 'glaze/shared/src/session/bound.rs' -/
@[reducible]
def _root_.pingo.session.bound.Block.Insts.ZeroizeZeroize : zeroize.Zeroize
  session.bound.Block := {
  zeroize := session.bound.Block.Insts.ZeroizeZeroize.zeroize
}

/-- [pingo::session::bound::{impl core::ops::drop::Drop for pingo::session::bound::Pool}::drop]:
    Source: 'glaze/shared/src/session/bound.rs' -/
def _root_.pingo.session.bound.Pool.Insts.CoreOpsDropDrop.drop
  (self : session.bound.Pool) : Result session.bound.Pool := do
  let v ← alloc.vec.Vec.clear Global self.blocks
  let v1 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize
      session.bound.Block.Insts.ZeroizeZeroize v
  ok { self with blocks := v1 }

/-- Trait implementation: [pingo::session::bound::{impl core::ops::drop::Drop for pingo::session::bound::Pool}]
    Source: 'glaze/shared/src/session/bound.rs' -/
@[reducible]
def _root_.pingo.session.bound.Pool.Insts.CoreOpsDropDrop : core.ops.drop.Drop
  session.bound.Pool := {
  drop := session.bound.Pool.Insts.CoreOpsDropDrop.drop
}

/-- [pingo::session::bound::draws]:
    Source: 'glaze/shared/src/session/bound.rs' -/
def _root_.pingo.session.bound.draws
  (key1 : key.Key) (pid : Array Std.U8 64#usize) (b : Std.Usize)
  (step : Std.U8) (view : Slice Std.U8) :
  Result glaze.draw.Draw
  := do
  let own ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
      32#usize)) key1.pairs key1.place
  let party ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
      key1.set key1.place
  let s ← lift (Array.to_slice own)
  let s1 ← lift (Array.to_slice pid)
  let a ← hash.number b
  let s2 ← lift (Array.to_slice a)
  let a1 ← hash.number party
  let s3 ← lift (Array.to_slice a1)
  let s4 ← lift (Array.to_slice (Array.make 1#usize [ step ]))
  let s5 ←
    lift (Array.to_slice (Array.make 6#usize [ s, s1, s2, s3, s4, view ]))
  glaze.draw.Draw.new (Rust.toStr "pingo/draw") s5

/-- [pingo::session::bound::fix]: loop body 0:
    Source: 'glaze/shared/src/session/bound.rs' -/
@[rust_loop_body]
def _root_.pingo.session.bound.fix_loop.body
  (late : Bool) (iter : core.ops.range.Range Std.Usize) (r : glaze.draw.Draw)
  (fixed : alloc.vec.Vec latent.Fixed)
  (salts : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 32#usize)))
  (radii : zeroize.Zeroizing (alloc.vec.Vec (Array Std.I128 16#usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × glaze.draw.Draw ×
    (alloc.vec.Vec latent.Fixed) × (zeroize.Zeroizing (alloc.vec.Vec (Array
    Std.U8 32#usize))) × (zeroize.Zeroizing (alloc.vec.Vec (Array Std.I128
    16#usize)))) ((alloc.vec.Vec latent.Fixed) × (zeroize.Zeroizing
    (alloc.vec.Vec (Array Std.I128 16#usize))) × (zeroize.Zeroizing
    (alloc.vec.Vec (Array Std.U8 32#usize)))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (fixed, radii, salts))
  | some k =>
    let (f, r1) ← latent.fix r
    let fixed1 ← alloc.vec.Vec.push fixed f
    let (r2, radii1) ←
      if late
      then
        do
        let (v, deref_mut_back) ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
            (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
            16#usize (zeroize.Zeroize.Blanket
            I128.Insts.ZeroizeDefaultIsZeroes))) radii
        let (a, index_mut_back) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
            Std.I128 16#usize)) v k
        let (r3, a1) ← latent.late.radii r1 a
        let v1 := index_mut_back a1
        let radii2 := deref_mut_back v1
        ok (r3, radii2)
      else ok (r1, radii)
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
        32#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)))
        salts
    let (a, r3) ← glaze.draw.Draw.key r2
    let v1 ← alloc.vec.Vec.push v a
    let salts1 := deref_mut_back v1
    ok (cont (iter1, r3, fixed1, salts1, radii1))

/-- [pingo::session::bound::fix]: loop 0:
    Source: 'glaze/shared/src/session/bound.rs' -/
@[rust_loop]
def _root_.pingo.session.bound.fix_loop
  (iter : core.ops.range.Range Std.Usize) (late : Bool) (r : glaze.draw.Draw)
  (fixed : alloc.vec.Vec latent.Fixed)
  (salts : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 32#usize)))
  (radii : zeroize.Zeroizing (alloc.vec.Vec (Array Std.I128 16#usize))) :
  Result ((alloc.vec.Vec latent.Fixed) × (zeroize.Zeroizing (alloc.vec.Vec
    (Array Std.I128 16#usize))) × (zeroize.Zeroizing (alloc.vec.Vec (Array
    Std.U8 32#usize))))
  := do
  loop
    (fun (iter1, r1, fixed1, salts1, radii1) => session.bound.fix_loop.body
      late iter1 r1 fixed1 salts1 radii1)
    (iter, r, fixed, salts, radii)

/-- [pingo::session::bound::fix]:
    Source: 'glaze/shared/src/session/bound.rs' -/
def _root_.pingo.session.bound.fix
  (key1 : key.Key) (pid : Array Std.U8 64#usize) (b : Std.Usize)
  (count : Std.Usize) (late : Bool) :
  Result ((alloc.vec.Vec latent.Fixed) × (zeroize.Zeroizing (alloc.vec.Vec
    (Array Std.I128 16#usize))) × (zeroize.Zeroizing (alloc.vec.Vec (Array
    Std.U8 32#usize))))
  := do
  let s ← lift (Array.to_slice (Std.Array.empty Std.U8))
  let r ← session.bound.draws key1 pid b 4#u8 s
  let fixed := alloc.vec.Vec.with_capacity latent.Fixed count
  let v := alloc.vec.Vec.with_capacity (Array Std.U8 32#usize) count
  let salts ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes))) v
  let a := Array.repeat 16#usize 0#i128
  let count1 ← if late
               then ok count
               else ok 0#usize
  let v1 ←
    alloc.vec.from_elem (core.clone.CloneArray 16#usize core.clone.CloneI128) a
      count1
  let radii ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (Array.Insts.ZeroizeZeroize 16#usize (zeroize.Zeroize.Blanket
      I128.Insts.ZeroizeDefaultIsZeroes))) v1
  session.bound.fix_loop { start := 0#usize, «end» := count } late r fixed
    salts radii

/-- [pingo::session::bound::early_known]:
    Source: 'glaze/shared/src/session/bound.rs' -/
def _root_.pingo.session.bound.early_known
  (key1 : key.Key) («name» : Slice Std.U8) (late : Bool) :
  Result seeds.Known
  := do
  let (sizes, leaf) ← names.bound.sizes late
  let s ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)
      sizes { «end» := leaf }
  seeds.Seeds.known key1.seeds session.EARLY «name» s 0#usize

/-- [pingo::session::bound::late_known]:
    Source: 'glaze/shared/src/session/bound.rs' -/
def _root_.pingo.session.bound.late_known
  (key1 : key.Key) («name» : Slice Std.U8) (late : Bool) :
  Result seeds.Known
  := do
  let (sizes, leaf) ← names.bound.sizes late
  let s ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)
      sizes { start := leaf }
  seeds.Seeds.known key1.seeds session.LATE «name» s params.FOLD

/-- [pingo::session::bound::scored]: loop body 0:
    Source: 'glaze/shared/src/session/bound.rs' -/
@[rust_loop_body]
def _root_.pingo.session.bound.scored_loop.body
  (turn : key.Turn) (v : alloc.vec.Vec glaze.latent.Latent)
  (z : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U16 13#usize)))
  (d : params.Derived) (picks : alloc.vec.Vec (Option glaze.steer.Pick))
  (iter : core.ops.range.Range Std.Usize) (draw : glaze.draw.Draw)
  (out : alloc.vec.Vec Std.U8) (z1 : zeroize.Zeroizing (alloc.vec.Vec Std.I64))
  (v1 : alloc.vec.Vec Std.U16) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × glaze.draw.Draw ×
    (alloc.vec.Vec Std.U8) × (zeroize.Zeroizing (alloc.vec.Vec Std.I64)) ×
    (alloc.vec.Vec Std.U16)) ((core.result.Result session.Scored Abort) ×
    glaze.draw.Draw × (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none =>
    ok (done (core.result.Result.Ok { picks, scores := z1, sent := v1 }, draw,
      out))
  | some k =>
    let o1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Option
        glaze.steer.Pick)) picks k
    match o1 with
    | none =>
      let a ← lift (core.num.U16.to_le_bytes 0#u16)
      let s ← lift (Array.to_slice a)
      let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
      let (v2, deref_mut_back) ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          I64.Insts.ZeroizeDefaultIsZeroes)) z1
      let v3 ← alloc.vec.Vec.push v2 0#i64
      let v4 ← alloc.vec.Vec.push v1 0#u16
      let z2 := deref_mut_back v3
      ok (cont (iter1, draw, out1, z2, v4))
    | some p =>
      let l ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          glaze.latent.Latent) v k
      let (o2, draw1) ← score.rounded draw d turn.shape.kappa p.c l
      let r ← core.option.Option.ok_or o2 Abort.Own
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let v2 ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
            (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
            13#usize (zeroize.Zeroize.Blanket
            U16.Insts.ZeroizeDefaultIsZeroes))) z
        let a ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
            Std.U16 13#usize)) v2 k
        let mask ← seeds.mask_of a
        let i ← lift (IScalar.hcast .U16 val)
        let i1 ← lift (core.num.U16.wrapping_sub i mask)
        let i2 ← 1#u16 <<< params.SCORE_BITS
        let i3 ← i2 - 1#u16
        let i4 ← lift (i1 &&& i3)
        let o3 ← ct.open core.marker.CopyU16 i4
        let a1 ← lift (core.num.U16.to_le_bytes o3)
        let s ← lift (Array.to_slice a1)
        let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
        let (v3, deref_mut_back) ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
            (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
            I64.Insts.ZeroizeDefaultIsZeroes)) z1
        let v4 ← alloc.vec.Vec.push v3 val
        let v5 ← alloc.vec.Vec.push v1 o3
        let z2 := deref_mut_back v4
        ok (cont (iter1, draw1, out1, z2, v5))
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r1 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            session.Scored (core.convert.FromSame Abort) residual
        ok (done (r1, draw1, out))

/-- [pingo::session::bound::scored]: loop 0:
    Source: 'glaze/shared/src/session/bound.rs' -/
@[rust_loop]
def _root_.pingo.session.bound.scored_loop
  (iter : core.ops.range.Range Std.Usize) (turn : key.Turn)
  (v : alloc.vec.Vec glaze.latent.Latent)
  (z : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U16 13#usize)))
  (draw : glaze.draw.Draw) (out : alloc.vec.Vec Std.U8) (d : params.Derived)
  (picks : alloc.vec.Vec (Option glaze.steer.Pick))
  (z1 : zeroize.Zeroizing (alloc.vec.Vec Std.I64)) (v1 : alloc.vec.Vec Std.U16)
  :
  Result ((core.result.Result session.Scored Abort) × glaze.draw.Draw ×
    (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, draw1, out1, z2, v2) => session.bound.scored_loop.body turn v
      z d picks iter1 draw1 out1 z2 v2)
    (iter, draw, out, z1, v1)

/-- [pingo::session::bound::scored]:
    Source: 'glaze/shared/src/session/bound.rs' -/
def _root_.pingo.session.bound.scored
  (key1 : key.Key) (turn : key.Turn)
  (picks : alloc.vec.Vec (Option glaze.steer.Pick)) (drawn : session.Drawn)
  (draw : glaze.draw.Draw) (out : alloc.vec.Vec Std.U8) :
  Result ((core.result.Result session.Scored Abort) × session.Drawn ×
    glaze.draw.Draw × (alloc.vec.Vec Std.U8))
  := do
  let g ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global key1.group
  let count := alloc.vec.Vec.len drawn.void
  let v := alloc.vec.Vec.with_capacity Std.I64 count
  let z ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket I64.Insts.ZeroizeDefaultIsZeroes)) v
  let (r, draw1, out1) ←
    session.bound.scored_loop { start := 0#usize, «end» := count } turn
      drawn.latents drawn.sums draw out g.d picks z (alloc.vec.Vec.new Std.U16)
  ok (r, drawn, draw1, out1)

/-- [pingo::session::bound::formed]:
    Source: 'glaze/shared/src/session/bound.rs' -/
def _root_.pingo.session.bound.formed
  (d : params.Derived) (st : relation.Statement) (witness : relation.Witness)
  (fixed : latent.Fixed) (early : session.bound.Early) (late : seeds.Known)
  (k : Std.Usize) (radii : Bool) :
  Result ((zeroize.Zeroizing (alloc.vec.Vec Std.I128)) × (zeroize.Zeroizing
    (Array field.Fe 19#usize)) × Bool)
  := do
  if radii
  then
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
        16#usize (zeroize.Zeroize.Blanket I64.Insts.ZeroizeDefaultIsZeroes)))
        early.radii
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.I64
        16#usize)) v k
    let (entries, good) ← relation.late.entries d st witness a
    let v1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        I128.Insts.ZeroizeDefaultIsZeroes)) entries
    let s := alloc.vec.Vec.deref v1
    let masked ← session.bound.late.masked_all s early.mask late
    let v2 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        I128.Insts.ZeroizeDefaultIsZeroes)) entries
    let s1 := alloc.vec.Vec.deref v2
    let v3 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        I128.Insts.ZeroizeDefaultIsZeroes)) masked
    let s2 := alloc.vec.Vec.deref v3
    let s3 := alloc.vec.Vec.deref late.fields
    let folding ← relation.late.prove d st witness s1 s2 s3
    ok (masked, folding, good)
  else
    let (entries, good) ← relation.entries d st witness
    let entries1 ←
      zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket I128.Insts.ZeroizeDefaultIsZeroes)) entries
    let good1 ← ct.secret core.core.marker.CopyBool good
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        I128.Insts.ZeroizeDefaultIsZeroes)) entries1
    let s := alloc.vec.Vec.deref v
    let masked ← session.masked_all fixed early.mask s late
    let v1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        I128.Insts.ZeroizeDefaultIsZeroes)) entries1
    let s1 := alloc.vec.Vec.deref v1
    let v2 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        I128.Insts.ZeroizeDefaultIsZeroes)) masked
    let s2 := alloc.vec.Vec.deref v2
    let s3 := alloc.vec.Vec.deref late.fields
    let folding ← relation.sealed.prove d st witness s1 s2 s3
    ok (masked, folding, good1)

/-- [pingo::session::bound::pass]:
    Source: 'glaze/shared/src/session/bound.rs' -/
def _root_.pingo.session.bound.pass
  (key1 : key.Key) (other : Std.Usize) (ct1 : Array Std.U8 64#usize)
  (k : Std.Usize) («from» : Std.Usize) («to» : Std.Usize) :
  Result (zeroize.Zeroizing (Array Std.U8 32#usize))
  := do
  let a := Array.repeat 32#usize 0#u8
  let out ←
    zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 32#usize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a
  let s ← lift (Array.to_slice (Array.make 3#usize [ k, «from», «to» ]))
  let input ← names.input ct1 s
  let a1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
      32#usize)) key1.pairs other
  let i ← key.Key.pair key1 other
  let s1 := alloc.vec.Vec.deref input
  let s2 ← stream.one (Rust.toStr "pingo/pass") a1 i s1
  let (a2, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) out
  let (s3, index_mut_back) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a2 ()
  let (_, s4) ← mldsa.keccak.Stream.squeeze s2 s3
  let a3 := index_mut_back s4
  ok (deref_mut_back a3)

/-- [pingo::session::bound::gates]: loop body 0:
    Source: 'glaze/shared/src/session/bound.rs' -/
@[rust_loop_body]
def _root_.pingo.session.bound.gates_loop.body
  (a : alloc.sync.Arc key.Group) (v : alloc.vec.Vec Std.Usize) (i : Std.Usize)
  (s : seeds.Seeds) (v1 : alloc.vec.Vec (Array Std.U8 32#usize))
  (v2 : alloc.vec.Vec (Option key.Turn)) (ct1 : Array Std.U8 64#usize)
  (actives : alloc.vec.Vec Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some a1 =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        actives a1
    if i1 != i
    then
      let i2 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
          actives a1
      let i3 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v
          i
      let i4 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
          actives a1
      let i5 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v
          i4
      let a2 ←
        session.gate
          {
            group := a,
            set := v,
            place := i,
            seeds := s,
            pairs := v1,
            turns := v2
          } i2 ct1 i3 i5
      let s1 ← lift (Array.to_slice a2)
      let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s1
      ok (cont (iter1, out1))
    else ok (cont (iter1, out))

/-- [pingo::session::bound::gates]: loop 0:
    Source: 'glaze/shared/src/session/bound.rs' -/
@[rust_loop]
def _root_.pingo.session.bound.gates_loop
  (iter : core.ops.range.Range Std.Usize) (a : alloc.sync.Arc key.Group)
  (v : alloc.vec.Vec Std.Usize) (i : Std.Usize) (s : seeds.Seeds)
  (v1 : alloc.vec.Vec (Array Std.U8 32#usize))
  (v2 : alloc.vec.Vec (Option key.Turn)) (ct1 : Array Std.U8 64#usize)
  (out : alloc.vec.Vec Std.U8) (actives : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => session.bound.gates_loop.body a v i s v1 v2 ct1
      actives iter1 out1)
    (iter, out)

/-- [pingo::session::bound::gates]:
    Source: 'glaze/shared/src/session/bound.rs' -/
def _root_.pingo.session.bound.gates
  (key1 : key.Key) (b : Std.Usize) (ct1 : Array Std.U8 64#usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let g ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global key1.group
  let i ← params.Row.turns g.d.row
  let i1 ← b % i
  let actives ← params.Row.actives g.d.row i1
  let i2 := alloc.vec.Vec.len actives
  session.bound.gates_loop { start := 0#usize, «end» := i2 } key1.group
    key1.set key1.place key1.seeds key1.pairs key1.turns ct1 out actives

/-- [pingo::session::bound::passes]: loop body 0:
    Source: 'glaze/shared/src/session/bound.rs' -/
@[rust_loop_body]
def _root_.pingo.session.bound.passes_loop.body
  (a : alloc.sync.Arc key.Group) (v : alloc.vec.Vec Std.Usize) (i : Std.Usize)
  (s : seeds.Seeds) (v1 : alloc.vec.Vec (Array Std.U8 32#usize))
  (v2 : alloc.vec.Vec (Option key.Turn)) (ct1 : Array Std.U8 64#usize)
  (k : Std.Usize) (actives : alloc.vec.Vec Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some a1 =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        actives a1
    if i1 != i
    then
      let i2 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
          actives a1
      let i3 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v
          i
      let i4 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
          actives a1
      let i5 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v
          i4
      let z ←
        session.bound.pass
          {
            group := a,
            set := v,
            place := i,
            seeds := s,
            pairs := v1,
            turns := v2
          } i2 ct1 k i3 i5
      let a2 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes)) z
      let s1 ←
        core.array.Array.index (core.ops.index.IndexSlice
          (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a2 ()
      let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s1
      ok (cont (iter1, out1))
    else ok (cont (iter1, out))

/-- [pingo::session::bound::passes]: loop 0:
    Source: 'glaze/shared/src/session/bound.rs' -/
@[rust_loop]
def _root_.pingo.session.bound.passes_loop
  (iter : core.ops.range.Range Std.Usize) (a : alloc.sync.Arc key.Group)
  (v : alloc.vec.Vec Std.Usize) (i : Std.Usize) (s : seeds.Seeds)
  (v1 : alloc.vec.Vec (Array Std.U8 32#usize))
  (v2 : alloc.vec.Vec (Option key.Turn)) (ct1 : Array Std.U8 64#usize)
  (k : Std.Usize) (out : alloc.vec.Vec Std.U8)
  (actives : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => session.bound.passes_loop.body a v i s v1 v2 ct1 k
      actives iter1 out1)
    (iter, out)

/-- [pingo::session::bound::passes]:
    Source: 'glaze/shared/src/session/bound.rs' -/
def _root_.pingo.session.bound.passes
  (key1 : key.Key) (b : Std.Usize) (ct1 : Array Std.U8 64#usize)
  (k : Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let g ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global key1.group
  let i ← params.Row.turns g.d.row
  let i1 ← b % i
  let actives ← params.Row.actives g.d.row i1
  let i2 := alloc.vec.Vec.len actives
  session.bound.passes_loop { start := 0#usize, «end» := i2 } key1.group
    key1.set key1.place key1.seeds key1.pairs key1.turns ct1 k out actives

/-- [pingo::session::bound::gated]: loop body 1:
    Source: 'glaze/shared/src/session/bound.rs' -/
@[rust_loop_body]
def _root_.pingo.session.bound.gated_loop0_loop0.body
  (g : zeroize.Zeroizing (Array Std.U8 32#usize))
  (iter : core.ops.range.Range Std.Usize)
  (want : zeroize.Zeroizing (Array Std.U8 32#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (Array Std.U8 32#usize))) (zeroize.Zeroizing (Array Std.U8 32#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done want)
  | some i =>
    let a ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) g
    let i1 ← Array.index_usize a i
    let (a1, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) want
    let i2 ← Array.index_usize a1 i
    let i3 ← lift (i2 ^^^ i1)
    let a2 ← Array.update a1 i i3
    let z := deref_mut_back a2
    ok (cont (iter1, z))

/-- [pingo::session::bound::gated]: loop 1:
    Source: 'glaze/shared/src/session/bound.rs' -/
@[rust_loop]
def _root_.pingo.session.bound.gated_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (want : zeroize.Zeroizing (Array Std.U8 32#usize))
  (g : zeroize.Zeroizing (Array Std.U8 32#usize)) :
  Result (zeroize.Zeroizing (Array Std.U8 32#usize))
  := do
  loop
    (fun (iter1, want1) => session.bound.gated_loop0_loop0.body g iter1 want1)
    (iter, want)

/-- [pingo::session::bound::gated]: loop body 0:
    Source: 'glaze/shared/src/session/bound.rs' -/
@[rust_loop_body]
def _root_.pingo.session.bound.gated_loop0.body
  (a : alloc.sync.Arc key.Group) (v : alloc.vec.Vec Std.Usize) (i : Std.Usize)
  (s : seeds.Seeds) (v1 : alloc.vec.Vec (Array Std.U8 32#usize))
  (v2 : alloc.vec.Vec (Option key.Turn)) (ct1 : Array Std.U8 64#usize)
  (iter : core.ops.range.Range Std.Usize)
  (want : zeroize.Zeroizing (Array Std.U8 32#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (Array Std.U8 32#usize))) (zeroize.Zeroizing (Array Std.U8 32#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done want)
  | some p =>
    if p != i
    then
      let i1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v
          p
      let i2 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v
          i
      let a1 ←
        session.gate
          {
            group := a,
            set := v,
            place := i,
            seeds := s,
            pairs := v1,
            turns := v2
          } p ct1 i1 i2
      let g ←
        zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 32#usize
          (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a1
      let want1 ←
        session.bound.gated_loop0_loop0 { start := 0#usize, «end» := 32#usize }
          want g
      ok (cont (iter1, want1))
    else ok (cont (iter1, want))

/-- [pingo::session::bound::gated]: loop 0:
    Source: 'glaze/shared/src/session/bound.rs' -/
@[rust_loop]
def _root_.pingo.session.bound.gated_loop0
  (iter : core.ops.range.Range Std.Usize) (a : alloc.sync.Arc key.Group)
  (v : alloc.vec.Vec Std.Usize) (i : Std.Usize) (s : seeds.Seeds)
  (v1 : alloc.vec.Vec (Array Std.U8 32#usize))
  (v2 : alloc.vec.Vec (Option key.Turn)) (ct1 : Array Std.U8 64#usize)
  (want : zeroize.Zeroizing (Array Std.U8 32#usize)) :
  Result (zeroize.Zeroizing (Array Std.U8 32#usize))
  := do
  loop
    (fun (iter1, want1) => session.bound.gated_loop0.body a v i s v1 v2 ct1
      iter1 want1)
    (iter, want)

/-- [pingo::session::bound::gated]:
    Source: 'glaze/shared/src/session/bound.rs' -/
def _root_.pingo.session.bound.gated
  (key1 : key.Key) (ct1 : Array Std.U8 64#usize) (sum : Slice Std.U8) :
  Result Bool
  := do
  let a := Array.repeat 32#usize 0#u8
  let want ←
    zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 32#usize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a
  let i := alloc.vec.Vec.len key1.set
  let want1 ←
    session.bound.gated_loop0 { start := 0#usize, «end» := i } key1.group
      key1.set key1.place key1.seeds key1.pairs key1.turns ct1 want
  let a1 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (Array.Insts.ZeroizeZeroize
      32#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) want1
  let s ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a1 ()
  let i1 ← session.bound.equal s sum
  let i2 ← ct.open core.marker.CopyU8 i1
  ok (i2 != 0#u8)

/-- [pingo::session::bound::take]:
    Source: 'glaze/shared/src/session/bound.rs' -/
def _root_.pingo.session.bound.take
  (pool : session.Rooted) (blocks : Slice session.bound.Block)
  (r : wire.Reader) :
  Result ((core.result.Result (Std.Usize × session.bound.Block) Abort) ×
    session.Rooted × (Slice session.bound.Block) × wire.Reader)
  := do
  let (r1, pool1, r2) ← session.take pool r
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (b, _) := val
    let (b1, index_mut_back) ← Slice.index_mut_usize blocks b
    let (b2, b3) := core.mem.replace b1 session.bound.Block.Used
    let blocks1 := index_mut_back b3
    ok (core.result.Result.Ok (b, b2), pool1, blocks1, r2)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r3 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (Std.Usize × session.bound.Block) (core.convert.FromSame Abort)
        residual
    ok (r3, pool1, blocks, r2)

/-- [pingo::session::bound::answered]:
    Source: 'glaze/shared/src/session/bound.rs' -/
def _root_.pingo.session.bound.answered
  (plain : session.Pool) (late : Bool) (request : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) Abort) × session.Pool)
  := do
  if late
  then session.bound.late.answer plain request
  else session.Pool.answer plain request

/-- [pingo::session::bound::put]:
    Source: 'glaze/shared/src/session/bound.rs' -/
def _root_.pingo.session.bound.put
  (pool : session.Rooted) (blocks : Slice session.bound.Block) (b : Std.Usize)
  (block : session.bound.Block) :
  Result (session.Rooted × (Slice session.bound.Block))
  := do
  let (_, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
      session.Block) pool.blocks b
  let (b1, index_mut_back1) ← Slice.index_mut_usize blocks b
  let blocks1 := index_mut_back1 b1
  let blocks2 ← Slice.update blocks1 b block
  let v := index_mut_back session.Block.Idle
  ok ({ pool with blocks := v }, blocks2)

/-- [pingo::session::bound::{pingo::session::bound::Pool}::name]:
    Source: 'glaze/shared/src/session/bound.rs' -/
def _root_.pingo.session.bound.Pool.name
  (key1 : key.bound.Key) (request : Slice Std.U8) (most : engine.Layout)
  (fresh : Array Std.U8 64#usize) :
  Result (core.result.Result (session.bound.Pool × (alloc.vec.Vec Std.U8))
    Abort)
  := do
  let o ← core.slice.Slice.split_last_chunk 32#usize request
  let r ← core.option.Option.ok_or o Abort.Malformed
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue p =>
    let (head, _) := p
    let a ←
      alloc.sync.Arc.Insts.CoreCloneClone.clone
        alloc.alloc.Global.Insts.CoreAllocAllocatorClone key1.inner
    let a1 := Array.repeat 64#usize 0#u8
    let r1 ← session.Pool.name a head most a1
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let (plain, _) := val
      let k ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global key1.inner
      let k1 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global key1.inner
      let own ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
          Std.U8 32#usize)) k.pairs k1.place
      let k2 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global key1.inner
      let k3 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global key1.inner
      let party ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
          k2.set k3.place
      let s ← lift (Array.to_slice own)
      let a2 ← hash.number party
      let s1 ← lift (Array.to_slice a2)
      let s2 ← lift (Array.to_slice key1.build)
      let s3 ← lift (Array.to_slice fresh)
      let s4 ← lift (Array.to_slice (Array.make 4#usize [ s, s1, s2, s3 ]))
      let «name» ← hash.bytes 32#usize (Rust.toStr "pingo/fresh") s4
      let name1 ←
        ct.open (Array.Insts.CoreMarkerCopy 32#usize core.marker.CopyU8) «name»
      let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 request
      let late ←
        key.bound.Form.Insts.CoreCmpPartialEqForm.eq key1.form
          key.bound.Form.Late
      let s5 ← lift (Array.to_slice name1)
      let v1 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s5
      ok (core.result.Result.Ok
        ({
           plain := { plain with stage := (session.Stage.Named v name1) },
           blocks := (alloc.vec.Vec.new session.bound.Block),
           late,
           waiting := none
         }, v1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (session.bound.Pool × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
        Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (session.bound.Pool × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
      Abort) residual

/-- [pingo::session::bound::{pingo::session::bound::Pool}::start]:
    Source: 'glaze/shared/src/session/bound.rs' -/
def _root_.pingo.session.bound.Pool.start
  (self : session.bound.Pool) (list : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) Abort) ×
    session.bound.Pool)
  := do
  let (out, p) ← session.Pool.start self.plain list
  session.bound.Pool.after { self with plain := p } out

/-- [pingo::session::bound::{pingo::session::bound::Pool}::roots_due]:
    Source: 'glaze/shared/src/session/bound.rs' -/
def _root_.pingo.session.bound.Pool.roots_due
  (self : session.bound.Pool) : Result Bool := do
  session.Pool.roots_due self.plain

/-- [pingo::session::bound::{pingo::session::bound::Pool}::coins]:
    Source: 'glaze/shared/src/session/bound.rs' -/
def _root_.pingo.session.bound.Pool.coins
  (self : session.bound.Pool) (reply : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) Abort) ×
    session.bound.Pool)
  := do
  let (out, p) ← session.Pool.coins self.plain reply
  session.bound.Pool.after { self with plain := p } out

/-- [pingo::session::bound::{pingo::session::bound::Pool}::root]: loop body 0:
    Source: 'glaze/shared/src/session/bound.rs' -/
@[rust_loop_body]
def _root_.pingo.session.bound.Pool.root_loop.body
  (b : Bool) («name» : alloc.vec.Vec Std.U8) (mask : seeds.Known)
  (fixed : alloc.vec.Vec latent.Fixed)
  (radii : zeroize.Zeroizing (alloc.vec.Vec (Array Std.I128 16#usize)))
  (salts : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 32#usize)))
  (iter : core.ops.range.Range Std.Usize)
  (leaves : alloc.vec.Vec (Array Std.U8 64#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U8 64#usize))) (alloc.vec.Vec (Array Std.U8 64#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done leaves)
  | some k =>
    let masked ←
      if b
      then
        do
        let f ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            latent.Fixed) fixed k
        let v ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
            (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
            16#usize (zeroize.Zeroize.Blanket
            I128.Insts.ZeroizeDefaultIsZeroes))) radii
        let a ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
            Std.I128 16#usize)) v k
        let z ← latent.late.rounded a
        let a1 ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
            (Array.Insts.ZeroizeZeroize 16#usize (zeroize.Zeroize.Blanket
            I64.Insts.ZeroizeDefaultIsZeroes)) z
        session.bound.late.masked_leaf f a1 mask
      else
        do
        let f ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            latent.Fixed) fixed k
        session.masked_leaf f mask
    let s := alloc.vec.Vec.deref «name»
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
        32#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)))
        salts
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
        32#usize)) v k
    let v1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        I128.Insts.ZeroizeDefaultIsZeroes)) masked
    let s1 := alloc.vec.Vec.deref v1
    let a1 ← names.leaf s k a s1
    let leaves1 ← alloc.vec.Vec.push leaves a1
    ok (cont (iter1, leaves1))

/-- [pingo::session::bound::{pingo::session::bound::Pool}::root]: loop 0:
    Source: 'glaze/shared/src/session/bound.rs' -/
@[rust_loop]
def _root_.pingo.session.bound.Pool.root_loop
  (iter : core.ops.range.Range Std.Usize) (b : Bool)
  («name» : alloc.vec.Vec Std.U8) (mask : seeds.Known)
  (fixed : alloc.vec.Vec latent.Fixed)
  (radii : zeroize.Zeroizing (alloc.vec.Vec (Array Std.I128 16#usize)))
  (salts : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 32#usize)))
  (leaves : alloc.vec.Vec (Array Std.U8 64#usize)) :
  Result (alloc.vec.Vec (Array Std.U8 64#usize))
  := do
  loop
    (fun (iter1, leaves1) => session.bound.Pool.root_loop.body b «name» mask
      fixed radii salts iter1 leaves1)
    (iter, leaves)

/-- [pingo::session::bound::{pingo::session::bound::Pool}::root]:
    Source: 'glaze/shared/src/session/bound.rs' -/
def _root_.pingo.session.bound.Pool.root
  (self : session.bound.Pool) (pid : Array Std.U8 64#usize) (b : Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (session.bound.Block × (alloc.vec.Vec Std.U8))
  := do
  let key1 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.plain.key
  let g ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global key1.group
  let party ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
      key1.set key1.place
  let i ← params.Row.turns g.d.row
  let i1 ← b % i
  let o ← names.slot g.d.row i1 key1.place
  let b1 := core.option.Option.is_none o
  if b1
  then ok (session.bound.Block.Idle, out)
  else
    let s ← lift (Array.to_slice (Array.make 2#usize [ b, party ]))
    let «name» ← names.input pid s
    let s1 := alloc.vec.Vec.deref «name»
    let mask ← session.bound.early_known key1 s1 self.late
    let (fixed, radii, salts) ←
      session.bound.fix key1 pid b self.plain.layout.attempts self.late
    let leaves :=
      alloc.vec.Vec.with_capacity (Array Std.U8 64#usize)
        self.plain.layout.attempts
    let leaves1 ←
      session.bound.Pool.root_loop
        { start := 0#usize, «end» := self.plain.layout.attempts } self.late
        «name» mask fixed radii salts leaves
    let s2 := alloc.vec.Vec.deref leaves1
    ct.open_slice (Array.Insts.CoreMarkerCopy 64#usize core.marker.CopyU8) s2
    let s3 := alloc.vec.Vec.deref «name»
    let s4 := alloc.vec.Vec.deref leaves1
    let nodes ← tree.build s3 s4
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
        64#usize)) nodes 1#usize
    let s5 ← lift (Array.to_slice a)
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s5
    let z ←
      zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
        (Array.Insts.ZeroizeZeroize 16#usize (zeroize.Zeroize.Blanket
        I64.Insts.ZeroizeDefaultIsZeroes))) (alloc.vec.Vec.new (Array Std.I64
        16#usize))
    ok (session.bound.Block.Rooted { mask, nodes, radii := z }, out1)

/-- [pingo::session::bound::{pingo::session::bound::Pool}::plant]: loop body 0:
    Source: 'glaze/shared/src/session/bound.rs' -/
@[rust_loop_body]
def _root_.pingo.session.bound.Pool.plant_loop.body
  (a : alloc.sync.Arc key.Key) (i : Std.Usize) (i1 : Std.Usize)
  (s : session.Stage) (v : alloc.vec.Vec session.bound.Block) (b : Bool)
  (o : Option session.Stage) (pid : Array Std.U8 64#usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8)
  (own : alloc.vec.Vec session.bound.Block)
  (blocks : alloc.vec.Vec session.Block) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8) × (alloc.vec.Vec session.bound.Block) × (alloc.vec.Vec
    session.Block)) ((alloc.vec.Vec Std.U8) × (alloc.vec.Vec
    session.bound.Block) × (alloc.vec.Vec session.Block)))
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none => ok (done (out, own, blocks))
  | some b1 =>
    let (b2, out1) ←
      session.bound.Pool.root
        {
          plain :=
            { key := a, layout := { blocks := i, attempts := i1 }, stage := s },
          blocks := v,
          late := b,
          waiting := o
        } pid b1 out
    let own1 ← alloc.vec.Vec.push own b2
    let blocks1 ← alloc.vec.Vec.push blocks session.Block.Idle
    ok (cont (iter1, out1, own1, blocks1))

/-- [pingo::session::bound::{pingo::session::bound::Pool}::plant]: loop 0:
    Source: 'glaze/shared/src/session/bound.rs' -/
@[rust_loop]
def _root_.pingo.session.bound.Pool.plant_loop
  (iter : core.ops.range.Range Std.Usize) (a : alloc.sync.Arc key.Key)
  (i : Std.Usize) (i1 : Std.Usize) (s : session.Stage)
  (v : alloc.vec.Vec session.bound.Block) (b : Bool) (o : Option session.Stage)
  (pid : Array Std.U8 64#usize) (out : alloc.vec.Vec Std.U8)
  (own : alloc.vec.Vec session.bound.Block)
  (blocks : alloc.vec.Vec session.Block) :
  Result ((alloc.vec.Vec Std.U8) × (alloc.vec.Vec session.bound.Block) ×
    (alloc.vec.Vec session.Block))
  := do
  loop
    (fun (iter1, out1, own1, blocks1) => session.bound.Pool.plant_loop.body a i
      i1 s v b o pid iter1 out1 own1 blocks1)
    (iter, out, own, blocks)

/-- [pingo::session::bound::{pingo::session::bound::Pool}::plant]:
    Source: 'glaze/shared/src/session/bound.rs' -/
def _root_.pingo.session.bound.Pool.plant
  (self : session.bound.Pool) (pid : Array Std.U8 64#usize)
  (coins : engine.Coins) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) Abort) ×
    session.bound.Pool)
  := do
  let key1 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.plain.key
  let g ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global key1.group
  let i ← names.roots_len g.d self.plain.layout key1.place
  let out := alloc.vec.Vec.with_capacity Std.U8 i
  let v ←
    alloc.vec.from_elem (core.clone.CloneallocvecVec
      field.Fe.Insts.CoreCloneClone) (alloc.vec.Vec.new field.Fe)
      g.d.row.active
  let i1 ← names.turns g.d.row self.plain.layout
  let v1 ←
    alloc.vec.from_elem (core.clone.CloneallocvecVec
      (core.clone.CloneallocvecVec field.Fe.Insts.CoreCloneClone)) v i1
  let kappa ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (alloc.vec.Vec.Insts.ZeroizeZeroize (alloc.vec.Vec.Insts.ZeroizeZeroize
      field.Fe.Insts.ZeroizeZeroize))) v1
  let (v2, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (alloc.vec.Vec.Insts.ZeroizeZeroize
      (alloc.vec.Vec.Insts.ZeroizeZeroize field.Fe.Insts.ZeroizeZeroize)))
      kappa
  let (s, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v2)
  let (r, s1, out1) ← session.Pool.mask_all self.plain pid s out
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let own :=
      alloc.vec.Vec.with_capacity session.bound.Block self.plain.layout.blocks
    let blocks :=
      alloc.vec.Vec.with_capacity session.Block self.plain.layout.blocks
    let v3 := deref_mut_back1 s1
    let kappa1 := deref_mut_back v3
    let (out2, own1, blocks1) ←
      session.bound.Pool.plant_loop
        { start := 0#usize, «end» := self.plain.layout.blocks } self.plain.key
        self.plain.layout.blocks self.plain.layout.attempts self.plain.stage
        self.blocks self.late self.waiting pid out1 own blocks
    let (v4, _) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (alloc.vec.Vec.Insts.ZeroizeZeroize
        (alloc.vec.Vec.Insts.ZeroizeZeroize field.Fe.Insts.ZeroizeZeroize)))
        kappa1
    let (kappa2, _) ←
      core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault (alloc.vec.Vec
        (alloc.vec.Vec field.Fe))) v4
    let ahead ←
      alloc.vec.from_elem (core.clone.CloneallocvecVec
        (core.clone.CloneallocvecVec field.Fe.Insts.CoreCloneClone))
        (alloc.vec.Vec.new (alloc.vec.Vec field.Fe)) self.plain.layout.blocks
    let v5 ← alloc.vec.CloneVec.clone core.clone.CloneU8 out2
    ok (core.result.Result.Ok out2,
      {
        self
          with
          plain :=
            {
              self.plain
                with
                stage :=
                  (session.Stage.Rooted
                    { pid, coins, kappa := kappa2, blocks := blocks1, ahead }
                    v5)
            },
          blocks := own1
      })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
    ok (r1, self)

/-- [pingo::session::bound::{pingo::session::bound::Pool}::roots]:
    Source: 'glaze/shared/src/session/bound.rs' -/
def _root_.pingo.session.bound.Pool.roots
  (self : session.bound.Pool) (reply : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) Abort) ×
    session.bound.Pool)
  := do
  let v ← alloc.vec.Vec.clear Global self.blocks
  let (s, s1) := core.mem.replace self.plain.stage session.Stage.Ended
  match s with
  | session.Stage.Named _ _ =>
    ok (core.result.Result.Err Abort.Refused,
      {
        self
          with
          plain := { self.plain with stage := s1 },
          blocks := v,
          waiting := none
      })
  | session.Stage.Coins pid engine1 =>
    let b ← engine.Engine.at_verdict engine1
    if b
    then
      let k ←
        alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.plain.key
      let r ← engine.Engine.step engine1 k reply
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        match val with
        | engine.Next.Send _ _ =>
          ok (core.result.Result.Err Abort.Refused,
            {
              self
                with
                plain := { self.plain with stage := s1 },
                blocks := v,
                waiting := none
            })
        | engine.Next.Pass coins =>
          session.bound.Pool.plant
            {
              self
                with
                plain := { self.plain with stage := s1 },
                blocks := v,
                waiting := none
            } pid coins
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r1 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
        ok (r1,
          {
            self
              with
              plain := { self.plain with stage := s1 },
              blocks := v,
              waiting := none
          })
    else
      ok (core.result.Result.Err Abort.Refused,
        {
          self
            with
            plain := { self.plain with stage := s1 },
            blocks := v,
            waiting := none
        })
  | session.Stage.Rooted _ _ =>
    ok (core.result.Result.Err Abort.Refused,
      {
        self
          with
          plain := { self.plain with stage := s1 },
          blocks := v,
          waiting := none
      })
  | session.Stage.Tossed _ _ _ _ =>
    ok (core.result.Result.Err Abort.Refused,
      {
        self
          with
          plain := { self.plain with stage := s1 },
          blocks := v,
          waiting := none
      })
  | session.Stage.Ready _ _ =>
    ok (core.result.Result.Err Abort.Refused,
      {
        self
          with
          plain := { self.plain with stage := s1 },
          blocks := v,
          waiting := none
      })
  | session.Stage.Ended =>
    ok (core.result.Result.Err Abort.Refused,
      {
        self
          with
          plain := { self.plain with stage := s1 },
          blocks := v,
          waiting := none
      })

/-- [pingo::session::bound::{pingo::session::bound::Pool}::toss]:
    Source: 'glaze/shared/src/session/bound.rs' -/
def _root_.pingo.session.bound.Pool.toss
  (self : session.bound.Pool) (request : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) Abort) ×
    session.bound.Pool)
  := do
  let (out, p) ← session.Pool.toss self.plain request
  session.bound.Pool.after { self with plain := p } out

/-- [pingo::session::bound::{pingo::session::bound::Pool}::ready]:
    Source: 'glaze/shared/src/session/bound.rs' -/
def _root_.pingo.session.bound.Pool.ready
  (self : session.bound.Pool) (coefficients : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) Abort) ×
    session.bound.Pool)
  := do
  let (out, p) ← session.Pool.ready self.plain coefficients
  let (r, self1) ← session.bound.Pool.after { self with plain := p } out
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    if self1.late
    then
      let (v, self2) ← session.bound.late.Pool.tags self1
      ok (core.result.Result.Ok v, self2)
    else ok (core.result.Result.Ok (alloc.vec.Vec.new Std.U8), self1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
    ok (r1, self1)

/-- [pingo::session::bound::{pingo::session::bound::Pool}::ahead]:
    Source: 'glaze/shared/src/session/bound.rs' -/
def _root_.pingo.session.bound.Pool.ahead
  (self : session.bound.Pool) (b : Std.Usize) :
  Result ((core.result.Result Unit Abort) × session.bound.Pool)
  := do
  if self.late
  then
    let (r, p) ← session.bound.late.ahead self.plain b
    ok (r, { self with plain := p })
  else
    let (r, p) ← session.Pool.ahead self.plain b
    ok (r, { self with plain := p })

/-- [pingo::session::bound::{pingo::session::bound::Pool}::close]:
    Source: 'glaze/shared/src/session/bound.rs' -/
def _root_.pingo.session.bound.Pool.close
  (self : session.bound.Pool) (b : Std.Usize) : Result session.bound.Pool := do
  let (s, v) ←
    match self.plain.stage with
    | session.Stage.Named _ _ => ok (self.plain.stage, self.blocks)
    | session.Stage.Coins _ _ => ok (self.plain.stage, self.blocks)
    | session.Stage.Rooted _ _ => ok (self.plain.stage, self.blocks)
    | session.Stage.Tossed _ _ _ _ => ok (self.plain.stage, self.blocks)
    | session.Stage.Ready _ _ =>
      do
      let i := alloc.vec.Vec.len self.blocks
      let v1 ←
        if b < i
        then
          do
          let (_, index_mut_back) ←
            alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
              session.bound.Block) self.blocks b
          ok (index_mut_back session.bound.Block.Used)
        else ok self.blocks
      ok (self.plain.stage, v1)
    | session.Stage.Ended => ok (session.Stage.Ended, self.blocks)
  let p ← session.Pool.close { self.plain with stage := s } b
  ok { self with plain := p, blocks := v }

/-- [pingo::session::bound::{pingo::session::bound::Pool}::commit]: loop body 1:
    Source: 'glaze/shared/src/session/bound.rs' -/
@[rust_loop_body]
def _root_.pingo.session.bound.Pool.commit_loop0_loop0.body
  (k : Std.Usize) (nonce1 : glaze.nonce.Nonce)
  (iter : core.ops.range.Range Std.Usize)
  (cells : zeroize.Zeroizing (alloc.vec.Vec Std.U32)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec Std.U32))) ((zeroize.Zeroizing (alloc.vec.Vec Std.U32)) ×
    glaze.nonce.Nonce))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (cells, nonce1))
  | some x =>
    let i ← names.CELLS
    let i1 ← k * i
    let «at» ← i1 + x
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) cells
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v
        «at»
    let i3 ← x / 256#usize
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U16
        256#usize)) nonce1.cells i3
    let i4 ← x % 256#usize
    let i5 ← Array.index_usize a i4
    let i6 ← lift (UScalar.cast .U32 i5)
    let i7 ← i2 + i6
    let (v1, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) cells
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
        v1 «at»
    let i8 ← lift (i7 &&& 1023#u32)
    let v2 := index_mut_back i8
    let cells1 := deref_mut_back v2
    ok (cont (iter1, cells1))

/-- [pingo::session::bound::{pingo::session::bound::Pool}::commit]: loop 1:
    Source: 'glaze/shared/src/session/bound.rs' -/
@[rust_loop]
def _root_.pingo.session.bound.Pool.commit_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (cells : zeroize.Zeroizing (alloc.vec.Vec Std.U32)) (k : Std.Usize)
  (nonce1 : glaze.nonce.Nonce) :
  Result ((zeroize.Zeroizing (alloc.vec.Vec Std.U32)) × glaze.nonce.Nonce)
  := do
  loop
    (fun (iter1, cells1) => session.bound.Pool.commit_loop0_loop0.body k nonce1
      iter1 cells1)
    (iter, cells)

/-- [pingo::session::bound::{pingo::session::bound::Pool}::commit]: loop body 2:
    Source: 'glaze/shared/src/session/bound.rs' -/
@[rust_loop_body]
def _root_.pingo.session.bound.Pool.commit_loop0_loop1.body
  (nonce1 : glaze.nonce.Nonce) (iter : core.ops.range.Range Std.Usize)
  (first : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U32 256#usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec (Array Std.U32 256#usize)))) (zeroize.Zeroizing
    (alloc.vec.Vec (Array Std.U32 256#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done first)
  | some l =>
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
        256#usize (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)))
        first
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.I64
        256#usize)) nonce1.y l
    let a1 ← glaze.fips.reduce a
    let v1 ← alloc.vec.Vec.push v a1
    let first1 := deref_mut_back v1
    ok (cont (iter1, first1))

/-- [pingo::session::bound::{pingo::session::bound::Pool}::commit]: loop 2:
    Source: 'glaze/shared/src/session/bound.rs' -/
@[rust_loop]
def _root_.pingo.session.bound.Pool.commit_loop0_loop1
  (iter : core.ops.range.Range Std.Usize) (nonce1 : glaze.nonce.Nonce)
  (first : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U32 256#usize))) :
  Result (zeroize.Zeroizing (alloc.vec.Vec (Array Std.U32 256#usize)))
  := do
  loop
    (fun (iter1, first1) => session.bound.Pool.commit_loop0_loop1.body nonce1
      iter1 first1)
    (iter, first)

/-- [pingo::session::bound::{pingo::session::bound::Pool}::commit]: loop body 0:
    Source: 'glaze/shared/src/session/bound.rs' -/
@[rust_loop_body]
def _root_.pingo.session.bound.Pool.commit_loop0.body
  (b : Bool) (a : alloc.sync.Arc key.Group) (v : alloc.vec.Vec Std.Usize)
  (i : Std.Usize) (s : seeds.Seeds)
  (v1 : alloc.vec.Vec (Array Std.U8 32#usize))
  (v2 : alloc.vec.Vec (Option key.Turn)) (a1 : Array Std.U8 64#usize)
  (a2 : Array Std.U8 64#usize) (b1 : Std.Usize) (party : Std.Usize)
  (turn : key.Turn) (fixed : alloc.vec.Vec latent.Fixed)
  (radii : zeroize.Zeroizing (alloc.vec.Vec (Array Std.I128 16#usize)))
  (label : stream.Label) (actives : alloc.vec.Vec Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (z : zeroize.Zeroizing (alloc.vec.Vec (Array Std.I64 16#usize)))
  (draw : glaze.draw.Draw) (cells : zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  (void : alloc.vec.Vec Bool)
  (nonces : alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec (Array Std.U32
  256#usize)))) (latents : alloc.vec.Vec glaze.latent.Latent) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec (Array Std.I64 16#usize))) × glaze.draw.Draw ×
    (zeroize.Zeroizing (alloc.vec.Vec Std.U32)) × (alloc.vec.Vec Bool) ×
    (alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec (Array Std.U32
    256#usize)))) × (alloc.vec.Vec glaze.latent.Latent)) ((zeroize.Zeroizing
    (alloc.vec.Vec (Array Std.I64 16#usize))) × (zeroize.Zeroizing
    (alloc.vec.Vec Std.U32)) × (alloc.vec.Vec Bool) × (alloc.vec.Vec
    (zeroize.Zeroizing (alloc.vec.Vec (Array Std.U32 256#usize)))) ×
    (alloc.vec.Vec glaze.latent.Latent)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (z, cells, void, nonces, latents))
  | some k =>
    let twist ← latent.twist a2 b1 k party
    let (z1, draw1, i1, i2, v3, nonce1) ←
      if b
      then
        do
        let f ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            latent.Fixed) fixed k
        let v4 ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
            (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
            16#usize (zeroize.Zeroize.Blanket
            I128.Insts.ZeroizeDefaultIsZeroes))) radii
        let a3 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
            Std.I128 16#usize)) v4 k
        let latent1 ← latent.late.draw f a3 twist
        let (v5, deref_mut_back) ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
            (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
            16#usize (zeroize.Zeroize.Blanket
            I64.Insts.ZeroizeDefaultIsZeroes))) z
        let v6 ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
            (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
            16#usize (zeroize.Zeroize.Blanket
            I128.Insts.ZeroizeDefaultIsZeroes))) radii
        let a4 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
            Std.I128 16#usize)) v6 k
        let z2 ← latent.late.rounded a4
        let a5 ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
            (Array.Insts.ZeroizeZeroize 16#usize (zeroize.Zeroize.Blanket
            I64.Insts.ZeroizeDefaultIsZeroes)) z2
        let v7 ← alloc.vec.Vec.push v5 a5
        let s1 := alloc.vec.Vec.deref actives
        let s2 ← lift (Array.to_slice (Array.make 2#usize [ b1, k ]))
        let v8 ← names.input a1 s2
        let s3 := alloc.vec.Vec.deref v8
        let veil ←
          nonce.late.veil
            {
              group := a,
              set := v,
              place := i,
              seeds := s,
              pairs := v1,
              turns := v2
            } label s1 s3
        let g ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global a
        let s4 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
            Std.I128) latent1.g { «end» := 256#usize }
        let v9 ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
            (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
            256#usize (zeroize.Zeroize.Blanket
            U32.Insts.ZeroizeDefaultIsZeroes))) veil
        let s5 := alloc.vec.Vec.deref v9
        let (nonce2, draw2) ← nonce.late.build draw g turn s4 s5
        let z3 := deref_mut_back v7
        ok (z3, draw2, latent1.shell, latent1.rho, latent1.g, nonce2)
      else
        do
        let f ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            latent.Fixed) fixed k
        let (latent1, draw2) ← latent.draw draw f twist
        let g ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global a
        let s1 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
            Std.I128) latent1.g { «end» := 256#usize }
        let (nonce2, draw3) ← nonce.build draw2 g turn s1
        ok (z, draw3, latent1.shell, latent1.rho, latent1.g, nonce2)
    let i3 ← names.CELLS
    let (cells1, nonce2) ←
      session.bound.Pool.commit_loop0_loop0 { start := 0#usize, «end» := i3 }
        cells k nonce1
    let v4 := alloc.vec.Vec.with_capacity (Array Std.U32 256#usize) 5#usize
    let first ←
      zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
        (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes))) v4
    let first1 ←
      session.bound.Pool.commit_loop0_loop1
        { start := 0#usize, «end» := 5#usize } nonce2 first
    let b2 ← latent.Twist.void twist
    let void1 ← alloc.vec.Vec.push void b2
    let latents1 ←
      alloc.vec.Vec.push latents ({ shell := i1, rho := i2, g := v3 } :
        glaze.latent.Latent)
    let nonces1 ← alloc.vec.Vec.push nonces first1
    ok (cont (iter1, z1, draw1, cells1, void1, nonces1, latents1))

/-- [pingo::session::bound::{pingo::session::bound::Pool}::commit]: loop 0:
    Source: 'glaze/shared/src/session/bound.rs' -/
@[rust_loop]
def _root_.pingo.session.bound.Pool.commit_loop0
  (iter : core.ops.range.Range Std.Usize) (b : Bool)
  (a : alloc.sync.Arc key.Group) (v : alloc.vec.Vec Std.Usize) (i : Std.Usize)
  (s : seeds.Seeds) (v1 : alloc.vec.Vec (Array Std.U8 32#usize))
  (v2 : alloc.vec.Vec (Option key.Turn)) (a1 : Array Std.U8 64#usize)
  (a2 : Array Std.U8 64#usize) (b1 : Std.Usize)
  (z : zeroize.Zeroizing (alloc.vec.Vec (Array Std.I64 16#usize)))
  (party : Std.Usize) (turn : key.Turn) (fixed : alloc.vec.Vec latent.Fixed)
  (radii : zeroize.Zeroizing (alloc.vec.Vec (Array Std.I128 16#usize)))
  (draw : glaze.draw.Draw) (cells : zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  (void : alloc.vec.Vec Bool)
  (nonces : alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec (Array Std.U32
  256#usize)))) (latents : alloc.vec.Vec glaze.latent.Latent)
  (label : stream.Label) (actives : alloc.vec.Vec Std.Usize) :
  Result ((zeroize.Zeroizing (alloc.vec.Vec (Array Std.I64 16#usize))) ×
    (zeroize.Zeroizing (alloc.vec.Vec Std.U32)) × (alloc.vec.Vec Bool) ×
    (alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec (Array Std.U32
    256#usize)))) × (alloc.vec.Vec glaze.latent.Latent))
  := do
  loop
    (fun (iter1, z1, draw1, cells1, void1, nonces1, latents1) =>
      session.bound.Pool.commit_loop0.body b a v i s v1 v2 a1 a2 b1 party turn
      fixed radii label actives iter1 z1 draw1 cells1 void1 nonces1 latents1)
    (iter, z, draw, cells, void, nonces, latents)

/-- [pingo::session::bound::{pingo::session::bound::Pool}::commit]:
    Source: 'glaze/shared/src/session/bound.rs' -/
def _root_.pingo.session.bound.Pool.commit
  (self : session.bound.Pool) (request : Slice Std.U8)
  (fresh : Array Std.U8 32#usize) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) Abort) ×
    session.bound.Pool)
  := do
  let key1 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.plain.key
  match self.plain.stage with
  | session.Stage.Named _ _ => ok (core.result.Result.Err Abort.Refused, self)
  | session.Stage.Coins _ _ => ok (core.result.Result.Err Abort.Refused, self)
  | session.Stage.Rooted _ _ => ok (core.result.Result.Err Abort.Refused, self)
  | session.Stage.Tossed _ _ _ _ =>
    ok (core.result.Result.Err Abort.Refused, self)
  | session.Stage.Ready pool ready =>
    let r ← wire.Reader.new request
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut self.blocks)
    let (r1, pool1, s1, r2) ← session.bound.take pool s r
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let (b, block) := val
      match block with
      | session.bound.Block.Idle =>
        let v := deref_mut_back s1
        ok (core.result.Result.Err Abort.Refused,
          {
            self
              with
              plain :=
                { self.plain with stage := (session.Stage.Ready pool1 ready) },
              blocks := v
          })
      | session.bound.Block.Approved _ =>
        let v := deref_mut_back s1
        ok (core.result.Result.Err Abort.Refused,
          {
            self
              with
              plain :=
                { self.plain with stage := (session.Stage.Ready pool1 ready) },
              blocks := v
          })
      | session.bound.Block.Passed _ _ =>
        let v := deref_mut_back s1
        ok (core.result.Result.Err Abort.Refused,
          {
            self
              with
              plain :=
                { self.plain with stage := (session.Stage.Ready pool1 ready) },
              blocks := v
          })
      | session.bound.Block.Rooted early =>
        let r3 ← wire.Reader.done r2
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          let g ←
            alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global key1.group
          let party ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
              Std.Usize) key1.set key1.place
          let r4 ← session.turn_of key1 b
          let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r4
          match cf2 with
          | core.ops.control_flow.ControlFlow.Continue val1 =>
            let i ← params.Row.turns g.d.row
            let i1 ← b % i
            let o ← names.slot g.d.row i1 key1.place
            let r5 ← core.option.Option.ok_or o Abort.Refused
            let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r5
            match cf3 with
            | core.ops.control_flow.ControlFlow.Continue val2 =>
              let (fixed, radii, salts) ←
                session.bound.fix key1 pool1.pid b self.plain.layout.attempts
                  self.late
              let a := Array.repeat 96#usize 0#u8
              let view ←
                zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 96#usize
                  (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a
              let (a1, deref_mut_back1) ←
                zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
                  (Array.Insts.ZeroizeZeroize 96#usize (zeroize.Zeroize.Blanket
                  U8.Insts.ZeroizeDefaultIsZeroes)) view
              let (s2, index_mut_back) ←
                core.array.Array.index_mut (core.ops.index.IndexMutSlice
                  (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) a1
                  { «end» := 64#usize }
              let s3 ← lift (Array.to_slice ready.tr)
              let s4 ←
                core.slice.Slice.copy_from_slice core.marker.CopyU8 s2 s3
              let a2 := index_mut_back s4
              let view1 := deref_mut_back1 a2
              let (a3, deref_mut_back2) ←
                zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
                  (Array.Insts.ZeroizeZeroize 96#usize (zeroize.Zeroize.Blanket
                  U8.Insts.ZeroizeDefaultIsZeroes)) view1
              let (s5, index_mut_back1) ←
                core.array.Array.index_mut (core.ops.index.IndexMutSlice
                  (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)) a3
                  { start := 64#usize }
              let s6 ← lift (Array.to_slice fresh)
              let s7 ←
                core.slice.Slice.copy_from_slice core.marker.CopyU8 s5 s6
              let a4 := index_mut_back1 s7
              let view2 := deref_mut_back2 a4
              let a5 ←
                zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                  (Array.Insts.ZeroizeZeroize 96#usize (zeroize.Zeroize.Blanket
                  U8.Insts.ZeroizeDefaultIsZeroes)) view2
              let s8 ←
                core.array.Array.index (core.ops.index.IndexSlice
                  (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a5 ()
              let draw ← session.bound.draws key1 pool1.pid b 5#u8 s8
              let a6 := Array.repeat 48#usize 0#u8
              let z ←
                zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 48#usize
                  (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a6
              let (a7, deref_mut_back3) ←
                zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
                  (Array.Insts.ZeroizeZeroize 48#usize (zeroize.Zeroize.Blanket
                  U8.Insts.ZeroizeDefaultIsZeroes)) z
              let (s9, index_mut_back2) ←
                core.array.Array.index_mut (core.ops.index.IndexMutSlice
                  (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a7 ()
              let (draw1, s10) ← glaze.draw.Draw.fill draw s9
              let a8 := index_mut_back2 s10
              let sd := deref_mut_back3 a8
              let a9 ←
                zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                  (Array.Insts.ZeroizeZeroize 48#usize (zeroize.Zeroize.Blanket
                  U8.Insts.ZeroizeDefaultIsZeroes)) sd
              let (cm, cells) ←
                names.bound.commit pool1.pid ready.tr b party a9
                  self.plain.layout.attempts
              let cm1 ←
                ct.open (Array.Insts.CoreMarkerCopy 64#usize
                  core.marker.CopyU8) cm
              let cells1 ←
                zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
                  (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes))
                  cells
              let latents :=
                alloc.vec.Vec.with_capacity glaze.latent.Latent
                  self.plain.layout.attempts
              let label ← nonce.late.label
              let i2 ← params.Row.turns g.d.row
              let i3 ← b % i2
              let actives ← params.Row.actives g.d.row i3
              let (v, deref_mut_back4) ←
                zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
                  (alloc.vec.Vec.Insts.ZeroizeZeroize
                  (Array.Insts.ZeroizeZeroize 16#usize (zeroize.Zeroize.Blanket
                  I64.Insts.ZeroizeDefaultIsZeroes))) early.radii
              let v1 ←
                zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                  (alloc.vec.Vec.Insts.ZeroizeZeroize
                  (Array.Insts.ZeroizeZeroize 16#usize (zeroize.Zeroize.Blanket
                  I128.Insts.ZeroizeDefaultIsZeroes))) radii
              let i4 := alloc.vec.Vec.len v1
              let v2 ← alloc.vec.Vec.reserve_exact Global v i4
              let z1 := deref_mut_back4 v2
              let v3 := deref_mut_back s1
              let (z2, cells2, void, nonces, latents1) ←
                session.bound.Pool.commit_loop0
                  { start := 0#usize, «end» := self.plain.layout.attempts }
                  self.late key1.group key1.set key1.place key1.seeds
                  key1.pairs key1.turns pool1.pid ready.tr b z1 party val1
                  fixed radii draw1 cells1 (alloc.vec.Vec.new Bool)
                  (alloc.vec.Vec.new (zeroize.Zeroizing (alloc.vec.Vec (Array
                  Std.U32 256#usize)))) latents label actives
              let s11 ← lift (Array.to_slice (Array.make 1#usize [ b ]))
              let input ← names.input pool1.pid s11
              let s12 := alloc.vec.Vec.deref input
              let v4 ←
                seeds.Seeds.bit_sums key1.seeds s12 g.d.row.active val2
                  self.plain.layout.attempts
              let sums ←
                zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
                  (Array.Insts.ZeroizeZeroize 13#usize (zeroize.Zeroize.Blanket
                  U16.Insts.ZeroizeDefaultIsZeroes))) v4
              let i5 ← names.CELL_BYTES
              let i6 ← self.plain.layout.attempts * i5
              let i7 ← 64#usize + i6
              let out := alloc.vec.Vec.with_capacity Std.U8 i7
              let s13 ← lift (Array.to_slice cm1)
              let out1 ←
                alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s13
              let v5 ←
                zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                  (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
                  U32.Insts.ZeroizeDefaultIsZeroes)) cells2
              let s14 := alloc.vec.Vec.deref v5
              let out2 ← wire.pack s14 10#u32 out1
              let (s15, deref_mut_back5) ← lift (alloc.vec.Vec.deref_mut v3)
              let (pool2, s16) ←
                session.bound.put pool1 s15 b (session.bound.Block.Committed
                  { early with radii := z2 }
                  {
                    fixed,
                    salts,
                    void,
                    latents := latents1,
                    nonces,
                    sums,
                    sd,
                    cm := cm1
                  })
              let v6 := deref_mut_back5 s16
              ok (core.result.Result.Ok out2,
                {
                  self
                    with
                    plain :=
                      {
                        self.plain
                          with
                          stage := (session.Stage.Ready pool2 ready)
                      },
                    blocks := v6
                })
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r6 ←
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
              let v := deref_mut_back s1
              ok (r6,
                {
                  self
                    with
                    plain :=
                      {
                        self.plain
                          with
                          stage := (session.Stage.Ready pool1 ready)
                      },
                    blocks := v
                })
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r5 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
            let v := deref_mut_back s1
            ok (r5,
              {
                self
                  with
                  plain :=
                    {
                      self.plain
                        with
                        stage := (session.Stage.Ready pool1 ready)
                    },
                  blocks := v
              })
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r4 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
          let v := deref_mut_back s1
          ok (r4,
            {
              self
                with
                plain :=
                  { self.plain with stage := (session.Stage.Ready pool1 ready)
                  },
                blocks := v
            })
      | session.bound.Block.Committed _ _ =>
        let v := deref_mut_back s1
        ok (core.result.Result.Err Abort.Refused,
          {
            self
              with
              plain :=
                { self.plain with stage := (session.Stage.Ready pool1 ready) },
              blocks := v
          })
      | session.bound.Block.Bound _ _ _ =>
        let v := deref_mut_back s1
        ok (core.result.Result.Err Abort.Refused,
          {
            self
              with
              plain :=
                { self.plain with stage := (session.Stage.Ready pool1 ready) },
              blocks := v
          })
      | session.bound.Block.Scored _ _ _ _ =>
        let v := deref_mut_back s1
        ok (core.result.Result.Err Abort.Refused,
          {
            self
              with
              plain :=
                { self.plain with stage := (session.Stage.Ready pool1 ready) },
              blocks := v
          })
      | session.bound.Block.Sealed _ =>
        let v := deref_mut_back s1
        ok (core.result.Result.Err Abort.Refused,
          {
            self
              with
              plain :=
                { self.plain with stage := (session.Stage.Ready pool1 ready) },
              blocks := v
          })
      | session.bound.Block.Used =>
        let v := deref_mut_back s1
        ok (core.result.Result.Err Abort.Refused,
          {
            self
              with
              plain :=
                { self.plain with stage := (session.Stage.Ready pool1 ready) },
              blocks := v
          })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r3 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
      let v := deref_mut_back s1
      ok (r3,
        {
          self
            with
            plain :=
              { self.plain with stage := (session.Stage.Ready pool1 ready) },
            blocks := v
        })
  | session.Stage.Ended => ok (core.result.Result.Err Abort.Refused, self)

/-- [pingo::session::bound::{pingo::session::bound::Pool}::reveal_for]: loop body 0:
    Source: 'glaze/shared/src/session/bound.rs' -/
@[rust_loop_body]
def _root_.pingo.session.bound.Pool.reveal_for_loop.body
  (a : alloc.sync.Arc key.Group) (v : alloc.vec.Vec Std.Usize) (i : Std.Usize)
  (s : seeds.Seeds) (v1 : alloc.vec.Vec (Array Std.U8 32#usize))
  (v2 : alloc.vec.Vec (Option key.Turn)) (party : Std.Usize)
  (ct1 : Array Std.U8 64#usize) (iter : core.ops.range.Range Std.Usize)
  (sd : zeroize.Zeroizing (Array Std.U8 48#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (Array Std.U8 48#usize))) (zeroize.Zeroizing (Array Std.U8 48#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sd)
  | some p =>
    if p != i
    then
      let i1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v
          p
      let a1 ←
        session.gate
          {
            group := a,
            set := v,
            place := i,
            seeds := s,
            pairs := v1,
            turns := v2
          } p ct1 i1 party
      let g ←
        zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 32#usize
          (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a1
      let i2 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v
          p
      let a2 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes)) g
      let s1 ←
        core.array.Array.index (core.ops.index.IndexSlice
          (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a2 ()
      let (a3, deref_mut_back) ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
          (Array.Insts.ZeroizeZeroize 48#usize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes)) sd
      let a4 ← names.cover ct1 i2 party s1 a3
      let sd1 := deref_mut_back a4
      ok (cont (iter1, sd1))
    else ok (cont (iter1, sd))

/-- [pingo::session::bound::{pingo::session::bound::Pool}::reveal_for]: loop 0:
    Source: 'glaze/shared/src/session/bound.rs' -/
@[rust_loop]
def _root_.pingo.session.bound.Pool.reveal_for_loop
  (iter : core.ops.range.Range Std.Usize) (a : alloc.sync.Arc key.Group)
  (v : alloc.vec.Vec Std.Usize) (i : Std.Usize) (s : seeds.Seeds)
  (v1 : alloc.vec.Vec (Array Std.U8 32#usize))
  (v2 : alloc.vec.Vec (Option key.Turn)) (party : Std.Usize)
  (ct1 : Array Std.U8 64#usize)
  (sd : zeroize.Zeroizing (Array Std.U8 48#usize)) :
  Result (zeroize.Zeroizing (Array Std.U8 48#usize))
  := do
  loop
    (fun (iter1, sd1) => session.bound.Pool.reveal_for_loop.body a v i s v1 v2
      party ct1 iter1 sd1)
    (iter, sd)

/-- [pingo::session::bound::{pingo::session::bound::Pool}::reveal_for]:
    Source: 'glaze/shared/src/session/bound.rs' -/
def _root_.pingo.session.bound.Pool.reveal_for
  (self : session.bound.Pool) (request : Slice Std.U8)
  (approval : session.Approval) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) Abort) ×
    session.bound.Pool)
  := do
  let key1 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.plain.key
  let g ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global key1.group
  let party ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
      key1.set key1.place
  let s ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) approval.did ()
  let g1 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global key1.group
  let s1 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) g1.did ()
  let b ←
    core.cmp.PartialEq.ne.trait_default (Slice.Insts.CoreCmpPartialEqSlice
      core.cmp.PartialEqU8) s s1
  if b
  then ok (core.result.Result.Err Abort.Refused, self)
  else
    let s2 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeFullSlice Std.U8)) approval.kid ()
    let g2 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global key1.group
    let s3 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeFullSlice Std.U8)) g2.kid ()
    let b1 ←
      core.cmp.PartialEq.ne.trait_default (Slice.Insts.CoreCmpPartialEqSlice
        core.cmp.PartialEqU8) s2 s3
    if b1
    then ok (core.result.Result.Err Abort.Refused, self)
    else
      let s4 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice
          Std.Usize) approval.set ()
      let s5 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice
          Std.Usize) key1.set ()
      let b2 ←
        core.cmp.PartialEq.ne.trait_default (Slice.Insts.CoreCmpPartialEqSlice
          core.cmp.PartialEqUsize) s4 s5
      if b2
      then ok (core.result.Result.Err Abort.Refused, self)
      else
        if approval.party != party
        then ok (core.result.Result.Err Abort.Refused, self)
        else
          match self.plain.stage with
          | session.Stage.Named _ _ =>
            ok (core.result.Result.Err Abort.Refused, self)
          | session.Stage.Coins _ _ =>
            ok (core.result.Result.Err Abort.Refused, self)
          | session.Stage.Rooted _ _ =>
            ok (core.result.Result.Err Abort.Refused, self)
          | session.Stage.Tossed _ _ _ _ =>
            ok (core.result.Result.Err Abort.Refused, self)
          | session.Stage.Ready pool ready =>
            let r ← wire.Reader.new request
            let (s6, deref_mut_back) ←
              lift (alloc.vec.Vec.deref_mut self.blocks)
            let (r1, pool1, s7, r2) ← session.bound.take pool s6 r
            let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
            match cf with
            | core.ops.control_flow.ControlFlow.Continue val =>
              let (b3, block) := val
              let g3 ←
                alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global key1.group
              let s8 := alloc.vec.Vec.deref approval.ctx
              let s9 := alloc.vec.Vec.deref approval.message
              let o ← mldsa.hash.mu g3.public.tr s8 s9
              let r3 ← core.option.Option.ok_or o Abort.Refused
              let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
              match cf1 with
              | core.ops.control_flow.ControlFlow.Continue val1 =>
                let i ← 64#usize * g.d.row.active
                let (r4, r5) ← wire.Reader.take r2 i
                let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r4
                match cf2 with
                | core.ops.control_flow.ControlFlow.Continue val2 =>
                  let i1 ← 32#usize * g.d.row.active
                  let i2 ← i1 + names.SD
                  let out := alloc.vec.Vec.with_capacity Std.U8 i2
                  match block with
                  | session.bound.Block.Idle =>
                    let (r6, r7) ← wire.Reader.array 64#usize r5
                    let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r6
                    match cf3 with
                    | core.ops.control_flow.ControlFlow.Continue val3 =>
                      let r8 ← wire.Reader.done r7
                      let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r8
                      match cf4 with
                      | core.ops.control_flow.ControlFlow.Continue _ =>
                        let ct1 ← names.content ready.tr b3 val1 val2 val3
                        let out1 ← session.bound.gates key1 b3 ct1 out
                        let v := deref_mut_back s7
                        let (s10, deref_mut_back1) ←
                          lift (alloc.vec.Vec.deref_mut v)
                        let (pool2, s11) ←
                          session.bound.put pool1 s10 b3
                            (session.bound.Block.Approved ct1)
                        let v1 := deref_mut_back1 s11
                        ok (core.result.Result.Ok out1,
                          {
                            self
                              with
                              plain :=
                                {
                                  self.plain
                                    with
                                    stage := (session.Stage.Ready pool2 ready)
                                },
                              blocks := v1
                          })
                      | core.ops.control_flow.ControlFlow.Break residual =>
                        let r9 ←
                          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                            (alloc.vec.Vec Std.U8) (core.convert.FromSame
                            Abort) residual
                        let v := deref_mut_back s7
                        ok (r9,
                          {
                            self
                              with
                              plain :=
                                {
                                  self.plain
                                    with
                                    stage := (session.Stage.Ready pool1 ready)
                                },
                              blocks := v
                          })
                    | core.ops.control_flow.ControlFlow.Break residual =>
                      let r8 ←
                        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                          (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort)
                          residual
                      let v := deref_mut_back s7
                      ok (r8,
                        {
                          self
                            with
                            plain :=
                              {
                                self.plain
                                  with
                                  stage := (session.Stage.Ready pool1 ready)
                              },
                            blocks := v
                        })
                  | session.bound.Block.Approved _ =>
                    let v := deref_mut_back s7
                    ok (core.result.Result.Err Abort.Refused,
                      {
                        self
                          with
                          plain :=
                            {
                              self.plain
                                with
                                stage := (session.Stage.Ready pool1 ready)
                            },
                          blocks := v
                      })
                  | session.bound.Block.Passed _ _ =>
                    let v := deref_mut_back s7
                    ok (core.result.Result.Err Abort.Refused,
                      {
                        self
                          with
                          plain :=
                            {
                              self.plain
                                with
                                stage := (session.Stage.Ready pool1 ready)
                            },
                          blocks := v
                      })
                  | session.bound.Block.Rooted _ =>
                    let v := deref_mut_back s7
                    ok (core.result.Result.Err Abort.Refused,
                      {
                        self
                          with
                          plain :=
                            {
                              self.plain
                                with
                                stage := (session.Stage.Ready pool1 ready)
                            },
                          blocks := v
                      })
                  | session.bound.Block.Committed early drawn =>
                    let i3 ← names.CELL_BYTES
                    let i4 ← self.plain.layout.attempts * i3
                    let (r6, r7) ← wire.Reader.take r5 i4
                    let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r6
                    match cf3 with
                    | core.ops.control_flow.ControlFlow.Continue val3 =>
                      let r8 ← wire.Reader.done r7
                      let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r8
                      match cf4 with
                      | core.ops.control_flow.ControlFlow.Continue _ =>
                        let i5 ← params.Row.turns g.d.row
                        let i6 ← b3 % i5
                        let o1 ← names.slot g.d.row i6 key1.place
                        let r9 ← core.option.Option.ok_or o1 Abort.Refused
                        let cf5 ← core.result.Result.Insts.CoreOpsTry.branch r9
                        match cf5 with
                        | core.ops.control_flow.ControlFlow.Continue val4 =>
                          let i7 ← 64#usize * val4
                          let i8 ← 64#usize * val4
                          let i9 ← i8 + 64#usize
                          let s10 ←
                            core.slice.index.Slice.index
                              (core.slice.index.SliceIndexRangeUsizeSlice
                              Std.U8) val2 { start := i7, «end» := i9 }
                          let s11 ←
                            core.array.Array.index (core.ops.index.IndexSlice
                              (core.slice.index.SliceIndexRangeFullSlice
                              Std.U8)) drawn.cm ()
                          let listed ←
                            core.slice.cmp.PartialEqSlice.eq
                              core.cmp.PartialEqU8 s10 s11
                          if listed
                          then
                            let a ← names.sum pool1.pid b3 val3
                            let ct1 ← names.content ready.tr b3 val1 val2 a
                            let out1 ← session.bound.gates key1 b3 ct1 out
                            let a1 ←
                              zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                                (Array.Insts.ZeroizeZeroize 48#usize
                                (zeroize.Zeroize.Blanket
                                U8.Insts.ZeroizeDefaultIsZeroes)) drawn.sd
                            let sd ←
                              zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize
                                48#usize (zeroize.Zeroize.Blanket
                                U8.Insts.ZeroizeDefaultIsZeroes)) a1
                            let v := deref_mut_back s7
                            let sd1 ←
                              session.bound.Pool.reveal_for_loop
                                { start := 0#usize, «end» := g.d.row.t }
                                key1.group key1.set key1.place key1.seeds
                                key1.pairs key1.turns party ct1 sd
                            let a2 ←
                              zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                                (Array.Insts.ZeroizeZeroize 48#usize
                                (zeroize.Zeroize.Blanket
                                U8.Insts.ZeroizeDefaultIsZeroes)) sd1
                            let s12 ←
                              core.array.Array.index (core.ops.index.IndexSlice
                                (core.slice.index.SliceIndexRangeFullSlice
                                Std.U8)) a2 ()
                            let out2 ←
                              alloc.vec.Vec.extend_from_slice
                                core.clone.CloneU8 out1 s12
                            let v1 ←
                              alloc.slice.Slice.to_vec core.clone.CloneU8 val2
                            let v2 ←
                              alloc.slice.Slice.to_vec core.clone.CloneU8 val3
                            let (s13, deref_mut_back1) ←
                              lift (alloc.vec.Vec.deref_mut v)
                            let (pool2, s14) ←
                              session.bound.put pool1 s13 b3
                                (session.bound.Block.Bound early drawn
                                {
                                  ct := ct1,
                                  mu := val1,
                                  cms := v1,
                                  padded := v2
                                })
                            let v3 := deref_mut_back1 s14
                            ok (core.result.Result.Ok out2,
                              {
                                self
                                  with
                                  plain :=
                                    {
                                      self.plain
                                        with
                                        stage :=
                                          (session.Stage.Ready pool2 ready)
                                    },
                                  blocks := v3
                              })
                          else
                            let v := deref_mut_back s7
                            ok (core.result.Result.Err Abort.Refused,
                              {
                                self
                                  with
                                  plain :=
                                    {
                                      self.plain
                                        with
                                        stage :=
                                          (session.Stage.Ready pool1 ready)
                                    },
                                  blocks := v
                              })
                        | core.ops.control_flow.ControlFlow.Break residual =>
                          let r10 ←
                            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                              (alloc.vec.Vec Std.U8) (core.convert.FromSame
                              Abort) residual
                          let v := deref_mut_back s7
                          ok (r10,
                            {
                              self
                                with
                                plain :=
                                  {
                                    self.plain
                                      with
                                      stage :=
                                        (session.Stage.Ready pool1 ready)
                                  },
                                blocks := v
                            })
                      | core.ops.control_flow.ControlFlow.Break residual =>
                        let r9 ←
                          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                            (alloc.vec.Vec Std.U8) (core.convert.FromSame
                            Abort) residual
                        let v := deref_mut_back s7
                        ok (r9,
                          {
                            self
                              with
                              plain :=
                                {
                                  self.plain
                                    with
                                    stage := (session.Stage.Ready pool1 ready)
                                },
                              blocks := v
                          })
                    | core.ops.control_flow.ControlFlow.Break residual =>
                      let r8 ←
                        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                          (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort)
                          residual
                      let v := deref_mut_back s7
                      ok (r8,
                        {
                          self
                            with
                            plain :=
                              {
                                self.plain
                                  with
                                  stage := (session.Stage.Ready pool1 ready)
                              },
                            blocks := v
                        })
                  | session.bound.Block.Bound _ _ _ =>
                    let v := deref_mut_back s7
                    ok (core.result.Result.Err Abort.Refused,
                      {
                        self
                          with
                          plain :=
                            {
                              self.plain
                                with
                                stage := (session.Stage.Ready pool1 ready)
                            },
                          blocks := v
                      })
                  | session.bound.Block.Scored _ _ _ _ =>
                    let v := deref_mut_back s7
                    ok (core.result.Result.Err Abort.Refused,
                      {
                        self
                          with
                          plain :=
                            {
                              self.plain
                                with
                                stage := (session.Stage.Ready pool1 ready)
                            },
                          blocks := v
                      })
                  | session.bound.Block.Sealed _ =>
                    let v := deref_mut_back s7
                    ok (core.result.Result.Err Abort.Refused,
                      {
                        self
                          with
                          plain :=
                            {
                              self.plain
                                with
                                stage := (session.Stage.Ready pool1 ready)
                            },
                          blocks := v
                      })
                  | session.bound.Block.Used =>
                    let v := deref_mut_back s7
                    ok (core.result.Result.Err Abort.Refused,
                      {
                        self
                          with
                          plain :=
                            {
                              self.plain
                                with
                                stage := (session.Stage.Ready pool1 ready)
                            },
                          blocks := v
                      })
                | core.ops.control_flow.ControlFlow.Break residual =>
                  let r6 ←
                    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                      (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort)
                      residual
                  let v := deref_mut_back s7
                  ok (r6,
                    {
                      self
                        with
                        plain :=
                          {
                            self.plain
                              with
                              stage := (session.Stage.Ready pool1 ready)
                          },
                        blocks := v
                    })
              | core.ops.control_flow.ControlFlow.Break residual =>
                let r4 ←
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                    (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort)
                    residual
                let v := deref_mut_back s7
                ok (r4,
                  {
                    self
                      with
                      plain :=
                        {
                          self.plain
                            with
                            stage := (session.Stage.Ready pool1 ready)
                        },
                      blocks := v
                  })
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r3 ←
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
              let v := deref_mut_back s7
              ok (r3,
                {
                  self
                    with
                    plain :=
                      {
                        self.plain
                          with
                          stage := (session.Stage.Ready pool1 ready)
                      },
                    blocks := v
                })
          | session.Stage.Ended =>
            ok (core.result.Result.Err Abort.Refused, self)

/-- [pingo::session::bound::{pingo::session::bound::Pool}::score]:
    Source: 'glaze/shared/src/session/bound.rs' -/
def _root_.pingo.session.bound.Pool.score
  (self : session.bound.Pool) (request : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) Abort) ×
    session.bound.Pool)
  := do
  let key1 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.plain.key
  match self.plain.stage with
  | session.Stage.Named _ _ => ok (core.result.Result.Err Abort.Refused, self)
  | session.Stage.Coins _ _ => ok (core.result.Result.Err Abort.Refused, self)
  | session.Stage.Rooted _ _ => ok (core.result.Result.Err Abort.Refused, self)
  | session.Stage.Tossed _ _ _ _ =>
    ok (core.result.Result.Err Abort.Refused, self)
  | session.Stage.Ready pool ready =>
    let r ← wire.Reader.new request
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut self.blocks)
    let (r1, pool1, s1, r2) ← session.bound.take pool s r
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let (b, block) := val
      match block with
      | session.bound.Block.Idle =>
        let v := deref_mut_back s1
        ok (core.result.Result.Err Abort.Refused,
          {
            self
              with
              plain :=
                { self.plain with stage := (session.Stage.Ready pool1 ready) },
              blocks := v
          })
      | session.bound.Block.Approved _ =>
        let v := deref_mut_back s1
        ok (core.result.Result.Err Abort.Refused,
          {
            self
              with
              plain :=
                { self.plain with stage := (session.Stage.Ready pool1 ready) },
              blocks := v
          })
      | session.bound.Block.Passed _ _ =>
        let v := deref_mut_back s1
        ok (core.result.Result.Err Abort.Refused,
          {
            self
              with
              plain :=
                { self.plain with stage := (session.Stage.Ready pool1 ready) },
              blocks := v
          })
      | session.bound.Block.Rooted _ =>
        let v := deref_mut_back s1
        ok (core.result.Result.Err Abort.Refused,
          {
            self
              with
              plain :=
                { self.plain with stage := (session.Stage.Ready pool1 ready) },
              blocks := v
          })
      | session.bound.Block.Committed _ _ =>
        let v := deref_mut_back s1
        ok (core.result.Result.Err Abort.Refused,
          {
            self
              with
              plain :=
                { self.plain with stage := (session.Stage.Ready pool1 ready) },
              blocks := v
          })
      | session.bound.Block.Bound early drawn bound =>
        let g ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global key1.group
        let r3 ← session.turn_of key1 b
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue val1 =>
          let (r4, r5) ← session.arrays 48#usize r2 g.d.row.active
          let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r4
          match cf2 with
          | core.ops.control_flow.ControlFlow.Continue val2 =>
            let (r6, r7) ← wire.Reader.take r5 32#usize
            let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r6
            match cf3 with
            | core.ops.control_flow.ControlFlow.Continue val3 =>
              let allowed ← session.bound.gated key1 bound.ct val3
              let r8 ← wire.Reader.done r7
              let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r8
              match cf4 with
              | core.ops.control_flow.ControlFlow.Continue _ =>
                if allowed
                then
                  let i ← params.Row.turns g.d.row
                  let i1 ← b % i
                  let v ← params.Row.actives g.d.row i1
                  let s2 := alloc.vec.Vec.deref v
                  let active ← session.parties key1 s2
                  let s3 := alloc.vec.Vec.deref active
                  let s4 := alloc.vec.Vec.deref bound.cms
                  let s5 := alloc.vec.Vec.deref bound.padded
                  let s6 := alloc.vec.Vec.deref val2
                  let r9 ← names.bound.open pool1.pid ready.tr b s3 s4 s5 s6
                  let cf5 ← core.result.Result.Insts.CoreOpsTry.branch r9
                  match cf5 with
                  | core.ops.control_flow.ControlFlow.Continue val4 =>
                    let s7 := alloc.vec.Vec.deref val4
                    let s8 := alloc.vec.Vec.deref drawn.void
                    let picks ← session.steer_all key1 bound.mu s7 s8
                    let s9 ← lift (Array.to_slice bound.ct)
                    let draw ← session.bound.draws key1 pool1.pid b 7#u8 s9
                    let i2 ← 2#usize * self.plain.layout.attempts
                    let out := alloc.vec.Vec.with_capacity Std.U8 i2
                    let (r10, drawn1, _, out1) ←
                      session.bound.scored key1 val1 picks drawn draw out
                    let cf6 ← core.result.Result.Insts.CoreOpsTry.branch r10
                    match cf6 with
                    | core.ops.control_flow.ControlFlow.Continue val5 =>
                      let v1 := deref_mut_back s1
                      let (s10, deref_mut_back1) ←
                        lift (alloc.vec.Vec.deref_mut v1)
                      let (pool2, s11) ←
                        session.bound.put pool1 s10 b
                          (session.bound.Block.Scored early drawn1 bound.ct
                          val5)
                      let v2 := deref_mut_back1 s11
                      ok (core.result.Result.Ok out1,
                        {
                          self
                            with
                            plain :=
                              {
                                self.plain
                                  with
                                  stage := (session.Stage.Ready pool2 ready)
                              },
                            blocks := v2
                        })
                    | core.ops.control_flow.ControlFlow.Break residual =>
                      let r11 ←
                        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                          (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort)
                          residual
                      let v1 := deref_mut_back s1
                      ok (r11,
                        {
                          self
                            with
                            plain :=
                              {
                                self.plain
                                  with
                                  stage := (session.Stage.Ready pool1 ready)
                              },
                            blocks := v1
                        })
                  | core.ops.control_flow.ControlFlow.Break residual =>
                    let r10 ←
                      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                        (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort)
                        residual
                    let v1 := deref_mut_back s1
                    ok (r10,
                      {
                        self
                          with
                          plain :=
                            {
                              self.plain
                                with
                                stage := (session.Stage.Ready pool1 ready)
                            },
                          blocks := v1
                      })
                else
                  let v := deref_mut_back s1
                  ok (core.result.Result.Err Abort.Test,
                    {
                      self
                        with
                        plain :=
                          {
                            self.plain
                              with
                              stage := (session.Stage.Ready pool1 ready)
                          },
                        blocks := v
                    })
              | core.ops.control_flow.ControlFlow.Break residual =>
                let r9 ←
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                    (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort)
                    residual
                let v := deref_mut_back s1
                ok (r9,
                  {
                    self
                      with
                      plain :=
                        {
                          self.plain
                            with
                            stage := (session.Stage.Ready pool1 ready)
                        },
                      blocks := v
                  })
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r8 ←
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
              let v := deref_mut_back s1
              ok (r8,
                {
                  self
                    with
                    plain :=
                      {
                        self.plain
                          with
                          stage := (session.Stage.Ready pool1 ready)
                      },
                    blocks := v
                })
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r6 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
            let v := deref_mut_back s1
            ok (r6,
              {
                self
                  with
                  plain :=
                    {
                      self.plain
                        with
                        stage := (session.Stage.Ready pool1 ready)
                    },
                  blocks := v
              })
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r4 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
          let v := deref_mut_back s1
          ok (r4,
            {
              self
                with
                plain :=
                  { self.plain with stage := (session.Stage.Ready pool1 ready)
                  },
                blocks := v
            })
      | session.bound.Block.Scored _ _ _ _ =>
        let v := deref_mut_back s1
        ok (core.result.Result.Err Abort.Refused,
          {
            self
              with
              plain :=
                { self.plain with stage := (session.Stage.Ready pool1 ready) },
              blocks := v
          })
      | session.bound.Block.Sealed _ =>
        let v := deref_mut_back s1
        ok (core.result.Result.Err Abort.Refused,
          {
            self
              with
              plain :=
                { self.plain with stage := (session.Stage.Ready pool1 ready) },
              blocks := v
          })
      | session.bound.Block.Used =>
        let v := deref_mut_back s1
        ok (core.result.Result.Err Abort.Refused,
          {
            self
              with
              plain :=
                { self.plain with stage := (session.Stage.Ready pool1 ready) },
              blocks := v
          })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r3 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
      let v := deref_mut_back s1
      ok (r3,
        {
          self
            with
            plain :=
              { self.plain with stage := (session.Stage.Ready pool1 ready) },
            blocks := v
        })
  | session.Stage.Ended => ok (core.result.Result.Err Abort.Refused, self)

/-- [pingo::session::bound::{pingo::session::bound::Pool}::prove]: loop body 0:
    Source: 'glaze/shared/src/session/bound.rs' -/
@[rust_loop_body]
def _root_.pingo.session.bound.Pool.prove_loop0.body
  (folding : zeroize.Zeroizing (Array field.Fe 19#usize))
  (iter : core.ops.range.Range Std.Usize)
  (proof : zeroize.Zeroizing (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec Std.U8))) (zeroize.Zeroizing (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done proof)
  | some i =>
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) proof
    let a ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 19#usize field.Fe.Insts.ZeroizeZeroize)
        folding
    let f ← Array.index_usize a i
    let a1 ← field.Fe.encode f
    let s ← lift (Array.to_slice a1)
    let v1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v s
    let proof1 := deref_mut_back v1
    ok (cont (iter1, proof1))

/-- [pingo::session::bound::{pingo::session::bound::Pool}::prove]: loop 0:
    Source: 'glaze/shared/src/session/bound.rs' -/
@[rust_loop]
def _root_.pingo.session.bound.Pool.prove_loop0
  (iter : core.ops.range.Range Std.Usize)
  (folding : zeroize.Zeroizing (Array field.Fe 19#usize))
  (proof : zeroize.Zeroizing (alloc.vec.Vec Std.U8)) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, proof1) => session.bound.Pool.prove_loop0.body folding iter1
      proof1)
    (iter, proof)

/-- [pingo::session::bound::{pingo::session::bound::Pool}::prove]: loop body 1:
    Source: 'glaze/shared/src/session/bound.rs' -/
@[rust_loop_body]
def _root_.pingo.session.bound.Pool.prove_loop1.body
  (a : alloc.sync.Arc key.Group) (v : alloc.vec.Vec Std.Usize) (i : Std.Usize)
  (s : seeds.Seeds) (v1 : alloc.vec.Vec (Array Std.U8 32#usize))
  (v2 : alloc.vec.Vec (Option key.Turn)) (party : Std.Usize)
  (ct1 : Array Std.U8 64#usize) (k : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (toward : zeroize.Zeroizing (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec Std.U8))) (zeroize.Zeroizing (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done toward)
  | some p =>
    if p != i
    then
      let (v3, deref_mut_back) ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes)) toward
      let i1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v
          p
      let z ←
        session.bound.pass
          {
            group := a,
            set := v,
            place := i,
            seeds := s,
            pairs := v1,
            turns := v2
          } p ct1 k i1 party
      let a1 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes)) z
      let s1 ←
        core.array.Array.index (core.ops.index.IndexSlice
          (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a1 ()
      let v4 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v3 s1
      let toward1 := deref_mut_back v4
      ok (cont (iter1, toward1))
    else ok (cont (iter1, toward))

/-- [pingo::session::bound::{pingo::session::bound::Pool}::prove]: loop 1:
    Source: 'glaze/shared/src/session/bound.rs' -/
@[rust_loop]
def _root_.pingo.session.bound.Pool.prove_loop1
  (iter : core.ops.range.Range Std.Usize) (a : alloc.sync.Arc key.Group)
  (v : alloc.vec.Vec Std.Usize) (i : Std.Usize) (s : seeds.Seeds)
  (v1 : alloc.vec.Vec (Array Std.U8 32#usize))
  (v2 : alloc.vec.Vec (Option key.Turn)) (party : Std.Usize)
  (ct1 : Array Std.U8 64#usize) (k : Std.Usize)
  (toward : zeroize.Zeroizing (alloc.vec.Vec Std.U8)) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, toward1) => session.bound.Pool.prove_loop1.body a v i s v1 v2
      party ct1 k iter1 toward1)
    (iter, toward)

/-- [pingo::session::bound::{pingo::session::bound::Pool}::prove]: loop body 2:
    Source: 'glaze/shared/src/session/bound.rs' -/
@[rust_loop_body]
def _root_.pingo.session.bound.Pool.prove_loop2.body
  (good : zeroize.Zeroizing Std.U8) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8)
  (proof : zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  («seal» : mldsa.keccak.Stream) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8) × (zeroize.Zeroizing (alloc.vec.Vec Std.U8)) × mldsa.keccak.Stream)
    ((alloc.vec.Vec Std.U8) × (zeroize.Zeroizing (alloc.vec.Vec Std.U8))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, proof))
  | some i =>
    let i1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes) good
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) proof
    let (i2, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U8) v
        i
    let i3 ← lift (i2 &&& i1)
    let v1 := index_mut_back i3
    let proof1 := deref_mut_back v1
    let v2 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) proof1
    let i4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) v2 i
    let (i5, seal1) ← mldsa.keccak.Stream.byte «seal»
    let i6 ← lift (i4 ^^^ i5)
    let out1 ← alloc.vec.Vec.push out i6
    ok (cont (iter1, out1, proof1, seal1))

/-- [pingo::session::bound::{pingo::session::bound::Pool}::prove]: loop 2:
    Source: 'glaze/shared/src/session/bound.rs' -/
@[rust_loop]
def _root_.pingo.session.bound.Pool.prove_loop2
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8)
  (good : zeroize.Zeroizing Std.U8)
  (proof : zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  («seal» : mldsa.keccak.Stream) :
  Result ((alloc.vec.Vec Std.U8) × (zeroize.Zeroizing (alloc.vec.Vec Std.U8)))
  := do
  loop
    (fun (iter1, out1, proof1, seal1) => session.bound.Pool.prove_loop2.body
      good iter1 out1 proof1 seal1)
    (iter, out, proof, «seal»)

/-- [pingo::session::bound::{pingo::session::bound::Pool}::prove]:
    Source: 'glaze/shared/src/session/bound.rs' -/
def _root_.pingo.session.bound.Pool.prove
  (self : session.bound.Pool) (request : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) Abort) ×
    session.bound.Pool)
  := do
  let key1 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.plain.key
  match self.plain.stage with
  | session.Stage.Named _ _ => ok (core.result.Result.Err Abort.Refused, self)
  | session.Stage.Coins _ _ => ok (core.result.Result.Err Abort.Refused, self)
  | session.Stage.Rooted _ _ => ok (core.result.Result.Err Abort.Refused, self)
  | session.Stage.Tossed _ _ _ _ =>
    ok (core.result.Result.Err Abort.Refused, self)
  | session.Stage.Ready pool ready =>
    let r ← wire.Reader.new request
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut self.blocks)
    let (r1, pool1, s1, r2) ← session.bound.take pool s r
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let (b, block) := val
      let g ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global key1.group
      let party ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
          key1.set key1.place
      let i ← 32#usize * g.d.row.active
      let i1 ← names.bound.proof_len g.d self.plain.layout self.late
      let i2 ← i + i1
      let out := alloc.vec.Vec.with_capacity Std.U8 i2
      match block with
      | session.bound.Block.Idle =>
        let v := deref_mut_back s1
        ok (core.result.Result.Err Abort.Refused,
          {
            self
              with
              plain :=
                { self.plain with stage := (session.Stage.Ready pool1 ready) },
              blocks := v
          })
      | session.bound.Block.Approved ct1 =>
        let (r3, r4) ← session.attempt r2 self.plain.layout
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue val1 =>
          let r5 ← wire.Reader.done r4
          let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r5
          match cf2 with
          | core.ops.control_flow.ControlFlow.Continue _ =>
            let out1 ← session.bound.passes key1 b ct1 val1 out
            let v := deref_mut_back s1
            let (s2, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v)
            let (pool2, s3) ←
              session.bound.put pool1 s2 b (session.bound.Block.Passed ct1
                val1)
            let v1 := deref_mut_back1 s3
            ok (core.result.Result.Ok out1,
              {
                self
                  with
                  plain :=
                    {
                      self.plain
                        with
                        stage := (session.Stage.Ready pool2 ready)
                    },
                  blocks := v1
              })
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r6 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
            let v := deref_mut_back s1
            ok (r6,
              {
                self
                  with
                  plain :=
                    {
                      self.plain
                        with
                        stage := (session.Stage.Ready pool1 ready)
                    },
                  blocks := v
              })
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r5 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
          let v := deref_mut_back s1
          ok (r5,
            {
              self
                with
                plain :=
                  { self.plain with stage := (session.Stage.Ready pool1 ready)
                  },
                blocks := v
            })
      | session.bound.Block.Passed _ _ =>
        let v := deref_mut_back s1
        ok (core.result.Result.Err Abort.Refused,
          {
            self
              with
              plain :=
                { self.plain with stage := (session.Stage.Ready pool1 ready) },
              blocks := v
          })
      | session.bound.Block.Rooted _ =>
        let v := deref_mut_back s1
        ok (core.result.Result.Err Abort.Refused,
          {
            self
              with
              plain :=
                { self.plain with stage := (session.Stage.Ready pool1 ready) },
              blocks := v
          })
      | session.bound.Block.Committed _ _ =>
        let v := deref_mut_back s1
        ok (core.result.Result.Err Abort.Refused,
          {
            self
              with
              plain :=
                { self.plain with stage := (session.Stage.Ready pool1 ready) },
              blocks := v
          })
      | session.bound.Block.Bound _ _ _ =>
        let v := deref_mut_back s1
        ok (core.result.Result.Err Abort.Refused,
          {
            self
              with
              plain :=
                { self.plain with stage := (session.Stage.Ready pool1 ready) },
              blocks := v
          })
      | session.bound.Block.Scored early drawn ct1 scored =>
        let r3 ← session.turn_of key1 b
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue val1 =>
          let (r4, r5) ← session.attempt r2 self.plain.layout
          let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r4
          match cf2 with
          | core.ops.control_flow.ControlFlow.Continue val2 =>
            let (r6, r7) ← session.scores r5 g.d.row.active
            let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r6
            match cf3 with
            | core.ops.control_flow.ControlFlow.Continue val3 =>
              let r8 ← wire.Reader.done r7
              let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r8
              match cf4 with
              | core.ops.control_flow.ControlFlow.Continue _ =>
                let i3 ← params.Row.turns g.d.row
                let i4 ← b % i3
                let o ← names.slot g.d.row i4 key1.place
                let r9 ← core.option.Option.ok_or o Abort.Refused
                let cf5 ← core.result.Result.Insts.CoreOpsTry.branch r9
                match cf5 with
                | core.ops.control_flow.ControlFlow.Continue val4 =>
                  let (o1, _) ←
                    alloc.vec.Vec.swap_remove Global scored.picks val2
                  let r10 ← core.option.Option.ok_or o1 Abort.Refused
                  let cf6 ← core.result.Result.Insts.CoreOpsTry.branch r10
                  match cf6 with
                  | core.ops.control_flow.ControlFlow.Continue val5 =>
                    let sent ←
                      alloc.vec.Vec.index
                        (core.slice.index.SliceIndexUsizeSlice Std.U16)
                        scored.sent val2
                    let i5 ←
                      alloc.vec.Vec.index
                        (core.slice.index.SliceIndexUsizeSlice Std.U16) val3
                        val4
                    if i5 != sent
                    then
                      let v := deref_mut_back s1
                      ok (core.result.Result.Err Abort.Refused,
                        {
                          self
                            with
                            plain :=
                              {
                                self.plain
                                  with
                                  stage := (session.Stage.Ready pool1 ready)
                              },
                            blocks := v
                        })
                    else
                      let i6 ← b * self.plain.layout.attempts
                      let i7 ← i6 + val2
                      let i8 ←
                        alloc.vec.Vec.index
                          (core.slice.index.SliceIndexUsizeSlice Std.U16)
                          pool1.coins.masked i7
                      let s2 := alloc.vec.Vec.deref val3
                      let b1 ← names.passes g.d i8 s2
                      if b1
                      then
                        let twist ← latent.twist ready.tr b val2 party
                        let matrix ← latent.Twist.matrix twist
                        let s3 ←
                          lift (Array.to_slice
                            (Array.make 2#usize [ b, party ]))
                        let v ← names.input pool1.pid s3
                        let s4 := alloc.vec.Vec.deref v
                        let s5 ←
                          core.array.Array.index (core.ops.index.IndexSlice
                            (core.slice.index.SliceIndexRangeToUsizeSlice
                            Std.U8)) val5.c_tilde { «end» := names.HASH }
                        let «name» ← names.statement s4 ct1 val2 s5
                        let s6 := alloc.vec.Vec.deref «name»
                        let s7 := alloc.vec.Vec.deref matrix
                        let a ← key.Turn.kappa_half val1
                        let kappa ←
                          zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize
                            128#usize (zeroize.Zeroize.Blanket
                            I64.Insts.ZeroizeDefaultIsZeroes)) a
                        let fixed ←
                          alloc.vec.Vec.index
                            (core.slice.index.SliceIndexUsizeSlice
                            latent.Fixed) drawn.fixed val2
                        let latent1 ←
                          alloc.vec.Vec.index
                            (core.slice.index.SliceIndexUsizeSlice
                            glaze.latent.Latent) drawn.latents val2
                        let i9 ← latent.radius latent1
                        let a1 ←
                          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                            (Array.Insts.ZeroizeZeroize 128#usize
                            (zeroize.Zeroize.Blanket
                            I64.Insts.ZeroizeDefaultIsZeroes)) kappa
                        let v1 ←
                          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                            (alloc.vec.Vec.Insts.ZeroizeZeroize
                            (zeroize.Zeroize.Blanket
                            I64.Insts.ZeroizeDefaultIsZeroes)) scored.scores
                        let i10 ←
                          alloc.vec.Vec.index
                            (core.slice.index.SliceIndexUsizeSlice Std.I64) v1
                            val2
                        let v2 ←
                          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                            (alloc.vec.Vec.Insts.ZeroizeZeroize
                            (Array.Insts.ZeroizeZeroize 13#usize
                            (zeroize.Zeroize.Blanket
                            U16.Insts.ZeroizeDefaultIsZeroes))) drawn.sums
                        let a2 ←
                          alloc.vec.Vec.index
                            (core.slice.index.SliceIndexUsizeSlice (Array
                            Std.U16 13#usize)) v2 val2
                        let (sizes, leaf) ← names.bound.sizes self.late
                        let s8 ←
                          lift (Array.to_slice
                            (Array.make 2#usize [ val2, party ]))
                        let v3 ← names.input ct1 s8
                        let s9 := alloc.vec.Vec.deref v3
                        let late ← session.bound.late_known key1 s9 self.late
                        let (masked, folding, holds) ←
                          session.bound.formed g.d
                            {
                              «name» := s6,
                              c := val5.c,
                              rotation := s7,
                              shift := twist.shift,
                              sent
                            }
                            {
                              a := fixed.a,
                              u := fixed.u,
                              shell := latent1.shell,
                              radius := i9,
                              kappa := a1,
                              score := i10,
                              sums := a2
                            } fixed early late val2 self.late
                        let v4 ←
                          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                            (alloc.vec.Vec.Insts.ZeroizeZeroize
                            (zeroize.Zeroize.Blanket
                            I128.Insts.ZeroizeDefaultIsZeroes)) masked
                        let s10 := alloc.vec.Vec.deref v4
                        let s11 := alloc.vec.Vec.deref sizes
                        let fits ← wire.masked_fit s10 s11 g.d.extra
                        let i11 ←
                          lift (UScalar.cast_fromBool .U8 (holds && fits))
                        let i12 ← core.hint.black_box i11
                        let i13 ← core.num.U8.wrapping_neg i12
                        let z ←
                          zeroize.Zeroizing.new (zeroize.Zeroize.Blanket
                            U8.Insts.ZeroizeDefaultIsZeroes) i13
                        let i14 ←
                          names.bound.proof_len g.d self.plain.layout self.late
                        let v5 := alloc.vec.Vec.with_capacity Std.U8 i14
                        let proof ←
                          zeroize.Zeroizing.new
                            (alloc.vec.Vec.Insts.ZeroizeZeroize
                            (zeroize.Zeroize.Blanket
                            U8.Insts.ZeroizeDefaultIsZeroes)) v5
                        let (v6, deref_mut_back1) ←
                          zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
                            (alloc.vec.Vec.Insts.ZeroizeZeroize
                            (zeroize.Zeroize.Blanket
                            U8.Insts.ZeroizeDefaultIsZeroes)) proof
                        let v7 ←
                          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                            (alloc.vec.Vec.Insts.ZeroizeZeroize
                            (Array.Insts.ZeroizeZeroize 32#usize
                            (zeroize.Zeroize.Blanket
                            U8.Insts.ZeroizeDefaultIsZeroes))) drawn.salts
                        let a3 ←
                          alloc.vec.Vec.index
                            (core.slice.index.SliceIndexUsizeSlice (Array
                            Std.U8 32#usize)) v7 val2
                        let s12 ← lift (Array.to_slice a3)
                        let v8 ←
                          alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v6
                            s12
                        let proof1 := deref_mut_back1 v8
                        let (v9, deref_mut_back2) ←
                          zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
                            (alloc.vec.Vec.Insts.ZeroizeZeroize
                            (zeroize.Zeroize.Blanket
                            U8.Insts.ZeroizeDefaultIsZeroes)) proof1
                        let s13 := alloc.vec.Vec.deref early.nodes
                        let v10 ← tree.path s13 val2
                        let s14 := alloc.vec.Vec.deref v10
                        let v11 ←
                          alloc.slice.Slice.concat
                            (Slice.Insts.AllocSliceConcatTVec
                            core.clone.CloneU8
                            (Array.Insts.CoreBorrowBorrowSlice Std.U8
                            64#usize)) s14
                        let s15 := alloc.vec.Vec.deref v11
                        let v12 ←
                          alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v9
                            s15
                        let v13 ←
                          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                            (alloc.vec.Vec.Insts.ZeroizeZeroize
                            (zeroize.Zeroize.Blanket
                            I128.Insts.ZeroizeDefaultIsZeroes)) masked
                        let s16 := alloc.vec.Vec.deref v13
                        let s17 := alloc.vec.Vec.deref sizes
                        let proof2 := deref_mut_back2 v12
                        let (v14, deref_mut_back3) ←
                          zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
                            (alloc.vec.Vec.Insts.ZeroizeZeroize
                            (zeroize.Zeroize.Blanket
                            U8.Insts.ZeroizeDefaultIsZeroes)) proof2
                        let v15 ← wire.pack_masked s16 s17 g.d.extra v14
                        let proof3 := deref_mut_back3 v15
                        let v16 := deref_mut_back s1
                        let proof4 ←
                          session.bound.Pool.prove_loop0
                            { start := 0#usize, «end» := params.FOLD } folding
                            proof3
                        let i15 ← 32#usize * g.d.row.t
                        let v17 := alloc.vec.Vec.with_capacity Std.U8 i15
                        let toward ←
                          zeroize.Zeroizing.new
                            (alloc.vec.Vec.Insts.ZeroizeZeroize
                            (zeroize.Zeroize.Blanket
                            U8.Insts.ZeroizeDefaultIsZeroes)) v17
                        let toward1 ←
                          session.bound.Pool.prove_loop1
                            { start := 0#usize, «end» := g.d.row.t } 
                            key1.group key1.set key1.place key1.seeds
                            key1.pairs key1.turns party ct1 val2 toward
                        let out1 ← session.bound.passes key1 b ct1 val2 out
                        let a4 ← lift (core.num.U16.to_le_bytes sent)
                        let s18 ← lift (Array.to_slice a4)
                        let i16 ←
                          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                            (zeroize.Zeroize.Blanket
                            U8.Insts.ZeroizeDefaultIsZeroes) z
                        let v18 ←
                          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                            (alloc.vec.Vec.Insts.ZeroizeZeroize
                            (zeroize.Zeroize.Blanket
                            U8.Insts.ZeroizeDefaultIsZeroes)) toward1
                        let s19 := alloc.vec.Vec.deref v18
                        let «seal» ←
                          names.bound.seal ct1 val2 party s18 i16 s19
                        let v19 ←
                          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                            (alloc.vec.Vec.Insts.ZeroizeZeroize
                            (zeroize.Zeroize.Blanket
                            U8.Insts.ZeroizeDefaultIsZeroes)) proof4
                        let i17 := alloc.vec.Vec.len v19
                        let (out2, proof5) ←
                          session.bound.Pool.prove_loop2
                            { start := 0#usize, «end» := i17 } out1 z proof4
                            «seal»
                        let v20 ←
                          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                            (alloc.vec.Vec.Insts.ZeroizeZeroize
                            (zeroize.Zeroize.Blanket
                            U8.Insts.ZeroizeDefaultIsZeroes)) proof5
                        let s20 ←
                          alloc.vec.Vec.index
                            (core.slice.index.SliceIndexRangeFromUsizeSlice
                            Std.U8) v20 { start := 32#usize }
                        let v21 ←
                          alloc.slice.Slice.to_vec core.clone.CloneU8 s20
                        let rest ←
                          zeroize.Zeroizing.new
                            (alloc.vec.Vec.Insts.ZeroizeZeroize
                            (zeroize.Zeroize.Blanket
                            U8.Insts.ZeroizeDefaultIsZeroes)) v21
                        let (v22, deref_mut_back4) ←
                          zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
                            (alloc.vec.Vec.Insts.ZeroizeZeroize
                            (zeroize.Zeroize.Blanket
                            I128.Insts.ZeroizeDefaultIsZeroes)) masked
                        let (s21, index_mut_back) ←
                          alloc.vec.Vec.index_mut
                            (core.slice.index.SliceIndexRangeFromUsizeSlice
                            Std.I128) v22 { start := leaf }
                        let s22 ←
                          Slice.Insts.ZeroizeZeroize.zeroize
                            I128.Insts.ZeroizeDefaultIsZeroes s21
                        let v23 := index_mut_back s22
                        let masked1 := deref_mut_back4 v23
                        let (v24, deref_mut_back5) ←
                          zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
                            (alloc.vec.Vec.Insts.ZeroizeZeroize
                            (zeroize.Zeroize.Blanket
                            I128.Insts.ZeroizeDefaultIsZeroes)) masked1
                        let v25 ← alloc.vec.Vec.truncate Global v24 leaf
                        let i18 := alloc.vec.Vec.len early.nodes
                        let i19 ← i18 / 2#usize
                        let i20 ← i19 + val2
                        let leaf1 ←
                          alloc.vec.Vec.index
                            (core.slice.index.SliceIndexUsizeSlice (Array
                            Std.U8 64#usize)) early.nodes i20
                        let (nonce1, _) ←
                          alloc.vec.Vec.swap_remove Global drawn.nonces val2
                        let masked2 := deref_mut_back5 v25
                        let (s23, deref_mut_back6) ←
                          lift (alloc.vec.Vec.deref_mut v16)
                        let (pool2, s24) ←
                          session.bound.put pool1 s23 b
                            (session.bound.Block.Sealed
                            {
                              kept :=
                                {
                                  ct := ct1,
                                  k := val2,
                                  pick := val5,
                                  sent,
                                  proof := (alloc.vec.Vec.new Std.U8),
                                  shift := twist.shift,
                                  matrix,
                                  early := early.mask,
                                  late,
                                  nonce := nonce1
                                },
                              rest,
                              masked := masked2,
                              leaf := leaf1,
                              good := z
                            })
                        let v26 := deref_mut_back6 s24
                        ok (core.result.Result.Ok out2,
                          {
                            self
                              with
                              plain :=
                                {
                                  self.plain
                                    with
                                    stage := (session.Stage.Ready pool2 ready)
                                },
                              blocks := v26
                          })
                      else
                        let v := deref_mut_back s1
                        ok (core.result.Result.Err Abort.Refused,
                          {
                            self
                              with
                              plain :=
                                {
                                  self.plain
                                    with
                                    stage := (session.Stage.Ready pool1 ready)
                                },
                              blocks := v
                          })
                  | core.ops.control_flow.ControlFlow.Break residual =>
                    let r11 ←
                      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                        (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort)
                        residual
                    let v := deref_mut_back s1
                    ok (r11,
                      {
                        self
                          with
                          plain :=
                            {
                              self.plain
                                with
                                stage := (session.Stage.Ready pool1 ready)
                            },
                          blocks := v
                      })
                | core.ops.control_flow.ControlFlow.Break residual =>
                  let r10 ←
                    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                      (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort)
                      residual
                  let v := deref_mut_back s1
                  ok (r10,
                    {
                      self
                        with
                        plain :=
                          {
                            self.plain
                              with
                              stage := (session.Stage.Ready pool1 ready)
                          },
                        blocks := v
                    })
              | core.ops.control_flow.ControlFlow.Break residual =>
                let r9 ←
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                    (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort)
                    residual
                let v := deref_mut_back s1
                ok (r9,
                  {
                    self
                      with
                      plain :=
                        {
                          self.plain
                            with
                            stage := (session.Stage.Ready pool1 ready)
                        },
                      blocks := v
                  })
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r8 ←
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
              let v := deref_mut_back s1
              ok (r8,
                {
                  self
                    with
                    plain :=
                      {
                        self.plain
                          with
                          stage := (session.Stage.Ready pool1 ready)
                      },
                    blocks := v
                })
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r6 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
            let v := deref_mut_back s1
            ok (r6,
              {
                self
                  with
                  plain :=
                    {
                      self.plain
                        with
                        stage := (session.Stage.Ready pool1 ready)
                    },
                  blocks := v
              })
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r4 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
          let v := deref_mut_back s1
          ok (r4,
            {
              self
                with
                plain :=
                  { self.plain with stage := (session.Stage.Ready pool1 ready)
                  },
                blocks := v
            })
      | session.bound.Block.Sealed _ =>
        let v := deref_mut_back s1
        ok (core.result.Result.Err Abort.Refused,
          {
            self
              with
              plain :=
                { self.plain with stage := (session.Stage.Ready pool1 ready) },
              blocks := v
          })
      | session.bound.Block.Used =>
        let v := deref_mut_back s1
        ok (core.result.Result.Err Abort.Refused,
          {
            self
              with
              plain :=
                { self.plain with stage := (session.Stage.Ready pool1 ready) },
              blocks := v
          })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r3 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
      let v := deref_mut_back s1
      ok (r3,
        {
          self
            with
            plain :=
              { self.plain with stage := (session.Stage.Ready pool1 ready) },
            blocks := v
        })
  | session.Stage.Ended => ok (core.result.Result.Err Abort.Refused, self)

/-- [pingo::session::bound::{pingo::session::bound::Pool}::answer]:
    Source: 'glaze/shared/src/session/bound.rs' -/
def _root_.pingo.session.bound.Pool.answer
  (self : session.bound.Pool) (request : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) Abort) ×
    session.bound.Pool)
  := do
  let key1 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.plain.key
  match self.plain.stage with
  | session.Stage.Named _ _ => ok (core.result.Result.Err Abort.Refused, self)
  | session.Stage.Coins _ _ => ok (core.result.Result.Err Abort.Refused, self)
  | session.Stage.Rooted _ _ => ok (core.result.Result.Err Abort.Refused, self)
  | session.Stage.Tossed _ _ _ _ =>
    ok (core.result.Result.Err Abort.Refused, self)
  | session.Stage.Ready pool r =>
    let r1 ← wire.Reader.new request
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut self.blocks)
    let (r2, pool1, s1, r3) ← session.bound.take pool s r1
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r2
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let (b, block) := val
      let (r4, _) ← wire.Reader.number r3
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r4
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        match block with
        | session.bound.Block.Idle =>
          let v := deref_mut_back s1
          ok (core.result.Result.Err Abort.Refused,
            {
              self
                with
                plain :=
                  { self.plain with stage := (session.Stage.Ready pool1 r) },
                blocks := v
            })
        | session.bound.Block.Approved _ =>
          let v := deref_mut_back s1
          ok (core.result.Result.Err Abort.Refused,
            {
              self
                with
                plain :=
                  { self.plain with stage := (session.Stage.Ready pool1 r) },
                blocks := v
            })
        | session.bound.Block.Passed ct1 passed =>
          if val1 = passed
          then
            let (_, index_mut_back) ←
              alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
                session.Block) pool1.blocks b
            let v := index_mut_back (session.Block.Approved ct1)
            let (out, p) ←
              session.bound.answered
                {
                  self.plain
                    with
                    stage := (session.Stage.Ready { pool1 with blocks := v } r)
                } self.late request
            let p1 ← session.Pool.close p b
            let v1 := deref_mut_back s1
            ok (out, { self with plain := p1, blocks := v1 })
          else
            let v := deref_mut_back s1
            ok (core.result.Result.Err Abort.Refused,
              {
                self
                  with
                  plain :=
                    { self.plain with stage := (session.Stage.Ready pool1 r) },
                  blocks := v
              })
        | session.bound.Block.Rooted _ =>
          let v := deref_mut_back s1
          ok (core.result.Result.Err Abort.Refused,
            {
              self
                with
                plain :=
                  { self.plain with stage := (session.Stage.Ready pool1 r) },
                blocks := v
            })
        | session.bound.Block.Committed _ _ =>
          let v := deref_mut_back s1
          ok (core.result.Result.Err Abort.Refused,
            {
              self
                with
                plain :=
                  { self.plain with stage := (session.Stage.Ready pool1 r) },
                blocks := v
            })
        | session.bound.Block.Bound _ _ _ =>
          let v := deref_mut_back s1
          ok (core.result.Result.Err Abort.Refused,
            {
              self
                with
                plain :=
                  { self.plain with stage := (session.Stage.Ready pool1 r) },
                blocks := v
            })
        | session.bound.Block.Scored _ _ _ _ =>
          let v := deref_mut_back s1
          ok (core.result.Result.Err Abort.Refused,
            {
              self
                with
                plain :=
                  { self.plain with stage := (session.Stage.Ready pool1 r) },
                blocks := v
            })
        | session.bound.Block.Sealed s2 =>
          let o ← core.slice.Slice.split_last_chunk 32#usize request
          let r5 ← core.option.Option.ok_or o Abort.Malformed
          let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r5
          match cf2 with
          | core.ops.control_flow.ControlFlow.Continue p =>
            let (plain, salt) := p
            let i ←
              alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                Std.Usize) key1.set key1.place
            let s3 ← lift (Array.to_slice (Array.make 2#usize [ b, i ]))
            let «name» ← names.input pool1.pid s3
            let s4 := alloc.vec.Vec.deref «name»
            let v ←
              zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
                I128.Insts.ZeroizeDefaultIsZeroes)) s2.masked
            let s5 := alloc.vec.Vec.deref v
            let a ← names.leaf s4 s2.kept.k salt s5
            let s6 ← lift (Array.to_slice a)
            let s7 ← lift (Array.to_slice s2.leaf)
            let opened ← session.bound.equal s6 s7
            let i1 ←
              zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)
                s2.good
            let i2 ← lift (opened &&& i1)
            let i3 ← ct.open core.marker.CopyU8 i2
            if i3 = 0#u8
            then
              let v1 := deref_mut_back s1
              ok (core.result.Result.Err Abort.Test,
                {
                  self
                    with
                    plain :=
                      { self.plain with stage := (session.Stage.Ready pool1 r)
                      },
                    blocks := v1
                })
            else
              let v1 ←
                zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                  (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
                  U8.Insts.ZeroizeDefaultIsZeroes)) s2.rest
              let s8 := alloc.vec.Vec.deref v1
              ct.open_slice core.marker.CopyU8 s8
              let s9 ←
                core.array.Array.index (core.ops.index.IndexSlice
                  (core.slice.index.SliceIndexRangeFullSlice Std.U8)) salt ()
              let v2 ←
                zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                  (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
                  U8.Insts.ZeroizeDefaultIsZeroes)) s2.rest
              let s10 := alloc.vec.Vec.deref v2
              let s11 ← lift (Array.to_slice (Array.make 2#usize [ s9, s10 ]))
              let v3 ←
                alloc.slice.Slice.concat (Slice.Insts.AllocSliceConcatTVec
                  core.clone.CloneU8 (Shared0T.Insts.CoreBorrowBorrow (Slice
                  Std.U8))) s11
              let (_, index_mut_back) ←
                alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
                  session.Block) pool1.blocks b
              let v4 :=
                index_mut_back (session.Block.Proved
                  { s2.kept with proof := v3 })
              let (out, p1) ←
                session.bound.answered
                  {
                    self.plain
                      with
                      stage :=
                        (session.Stage.Ready { pool1 with blocks := v4 } r)
                  } self.late plain
              let p2 ← session.Pool.close p1 b
              let v5 := deref_mut_back s1
              ok (out, { self with plain := p2, blocks := v5 })
          | core.ops.control_flow.ControlFlow.Break residual =>
            let out ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
            let v := deref_mut_back s1
            ok (out,
              {
                self
                  with
                  plain :=
                    { self.plain with stage := (session.Stage.Ready pool1 r) },
                  blocks := v
              })
        | session.bound.Block.Used =>
          let v := deref_mut_back s1
          ok (core.result.Result.Err Abort.Refused,
            {
              self
                with
                plain :=
                  { self.plain with stage := (session.Stage.Ready pool1 r) },
                blocks := v
            })
      | core.ops.control_flow.ControlFlow.Break residual =>
        let out ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
        let v := deref_mut_back s1
        ok (out,
          {
            self
              with
              plain :=
                { self.plain with stage := (session.Stage.Ready pool1 r) },
              blocks := v
          })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let out ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
      let v := deref_mut_back s1
      ok (out,
        {
          self
            with
            plain := { self.plain with stage := (session.Stage.Ready pool1 r) },
            blocks := v
        })
  | session.Stage.Ended => ok (core.result.Result.Err Abort.Refused, self)

end pingo
