-- Written by code/translate.sh from the crate freshet. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Freshet.Types
import Rust.Freshet.Ext
import Rust.Freshet.Funs.Holding
import Rust.Freshet.Funs.PrepareLabel
import Rust.Freshet.Funs.PrepareLot
import Rust.Freshet.Funs.PrepareShape
import Rust.Freshet.Funs.PrepareValues
import Rust.Freshet.Funs.Setting
import Rust.Freshet.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace freshet

variable [X : Ext]

/-- [freshet::prepare::deal::DEAL]
    Source: 'freshet/src/prepare/deal.rs' -/
@[global_simps, irreducible]
def _root_.freshet.prepare.deal.DEAL : Array Std.U8 12#usize :=
  Array.make 12#usize [
    102#u8, 114#u8, 101#u8, 115#u8, 104#u8, 101#u8, 116#u8, 47#u8, 100#u8,
    101#u8, 97#u8, 108#u8
    ]

/-- [freshet::prepare::deal::sealed]:
    Source: 'freshet/src/prepare/deal.rs' -/
def _root_.freshet.prepare.deal.sealed
  (group : prepare.shape.Group) (sid : Array Std.U8 64#usize) (i : Std.Usize)
  (once : Slice Std.U8) (front : Slice Std.U8) :
  Result Bool
  := do
  let a ← prepare.shape.Group.header_len group
  let b ← a + prepare.shape.ONCE_LEN
  let i1 ← prepare.shape.SEAL_LEN
  let c ← a + i1
  let s ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) front
      { start := c }
  let a1 ← prepare.label.digests s
  let b1 ← nilas.commit.digest_at front 0#usize a1
  if b1
  then
    let s1 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) front { start := a, «end» := b }
    let a2 ← prepare.label.key s1
    let s2 ← lift (Array.to_slice a2)
    let b2 ← range_keys.wire.equal once s2
    if b2
    then
      let s3 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) front
          { start := a, «end» := b }
      let s4 ← lift (Array.to_slice prepare.deal.DEAL)
      let i2 ← lift (UScalar.cast .U8 i)
      let s5 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) front
          { «end» := a }
      let a3 ← prepare.label.header sid i2 s5
      let s6 ← lift (Array.to_slice a3)
      let s7 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) front
          { start := b, «end» := c }
      nilas.ext.verify mldsa.params.Set.MlDsa87 s3 s4 s6 s7
    else ok false
  else ok false

/-- [freshet::prepare::deal::named]:
    Source: 'freshet/src/prepare/deal.rs' -/
def _root_.freshet.prepare.deal.named
  (header : Slice Std.U8) (l : Std.Usize) (key : Slice Std.U8)
  (parcel : Slice Std.U8) :
  Result Bool
  := do
  let i ← l - 1#usize
  let i1 ← 64#usize * i
  let i2 ← 128#usize + i1
  let a ← prepare.label.parcel key parcel
  nilas.commit.digest_at header i2 a

/-- [freshet::prepare::deal::values]:
    Source: 'freshet/src/prepare/deal.rs' -/
def _root_.freshet.prepare.deal.values
  (bytes : Slice Std.U8) (n : Std.Usize) :
  Result (core.result.Result (alloc.vec.Vec Std.U32) Abort)
  := do
  let r ← range_keys.wire.get_values bytes n
  match r with
  | core.result.Result.Ok values => ok (core.result.Result.Ok values)
  | core.result.Result.Err _ => ok (core.result.Result.Err Abort.Malformed)

/-- [freshet::prepare::deal::claimed]: loop body 0:
    Source: 'freshet/src/prepare/deal.rs' -/
@[rust_loop_body]
def _root_.freshet.prepare.deal.claimed_loop.body
  (scores : Slice Std.U32) (each : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (rows : alloc.vec.Vec (alloc.vec.Vec Std.U32)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U32))) (alloc.vec.Vec (alloc.vec.Vec Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done rows)
  | some j =>
    let i ← each * j
    let i1 ← j + 1#usize
    let i2 ← each * i1
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U32) scores { start := i, «end» := i2 }
    let v ← alloc.slice.Slice.to_vec core.clone.CloneU32 s
    let rows1 ← alloc.vec.Vec.push rows v
    ok (cont (iter1, rows1))

/-- [freshet::prepare::deal::claimed]: loop 0:
    Source: 'freshet/src/prepare/deal.rs' -/
@[rust_loop]
def _root_.freshet.prepare.deal.claimed_loop
  (iter : core.ops.range.Range Std.Usize) (scores : Slice Std.U32)
  (each : Std.Usize) (rows : alloc.vec.Vec (alloc.vec.Vec Std.U32)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, rows1) => prepare.deal.claimed_loop.body scores each iter1
      rows1)
    (iter, rows)

/-- [freshet::prepare::deal::claimed]:
    Source: 'freshet/src/prepare/deal.rs' -/
def _root_.freshet.prepare.deal.claimed
  (scores : Slice Std.U32) (base : Slice Std.U32) (l : Std.Usize) :
  Result (alloc.vec.Vec Std.U32)
  := do
  let i := Slice.len scores
  let i1 := Slice.len base
  let each ← i / i1
  let i2 := Slice.len base
  let rows ←
    prepare.deal.claimed_loop { start := 0#usize, «end» := i2 } scores each
      (alloc.vec.Vec.new (alloc.vec.Vec Std.U32))
  let s := alloc.vec.Vec.deref rows
  let i3 ← lift (UScalar.cast .U32 l)
  let v ← range_keys.share.lagrange base i3
  let s1 := alloc.vec.Vec.deref v
  range_keys.share.blend s s1 0#usize each

/-- [freshet::prepare::deal::salted]:
    Source: 'freshet/src/prepare/deal.rs' -/
def _root_.freshet.prepare.deal.salted
  (group : prepare.shape.Group) (sieve : Array Std.U8 98#usize)
  (high : Slice Std.U32) (a : Std.Usize) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  := do
  let i ← setting.Setting.share_len group.setting
  let i1 ← 32#usize + i
  let v := alloc.vec.Vec.with_capacity Std.U8 i1
  let out ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v
  let (v1, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) out
  let a1 ← prepare.label.grain sieve a
  let s ← lift (Array.to_slice a1)
  let v2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v1 s
  let out1 := deref_mut_back v2
  let (v3, deref_mut_back1) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) out1
  let i2 ← prepare.shape.Group.width group
  let i3 ← i2 * a
  let i4 ← prepare.shape.Group.width group
  let i5 ← a + 1#usize
  let i6 ← i4 * i5
  let s1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      Std.U32) high { start := i3, «end» := i6 }
  let v4 ← holding.put_share v3 s1
  ok (deref_mut_back1 v4)

/-- [freshet::prepare::deal::leaves]: loop body 0:
    Source: 'freshet/src/prepare/deal.rs' -/
@[rust_loop_body]
def _root_.freshet.prepare.deal.leaves_loop.body
  (group : prepare.shape.Group) (sieve : Array Std.U8 98#usize)
  (high : Slice Std.U32) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some a =>
    let s ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) sieve
        { «end» := 66#usize }
    let z ← prepare.deal.salted group sieve high a
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) z
    let s1 := alloc.vec.Vec.deref v
    let a1 ← prepare.label.leaf s s1
    let s2 ← lift (Array.to_slice a1)
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s2
    ok (cont (iter1, out1))

/-- [freshet::prepare::deal::leaves]: loop 0:
    Source: 'freshet/src/prepare/deal.rs' -/
@[rust_loop]
def _root_.freshet.prepare.deal.leaves_loop
  (iter : core.ops.range.Range Std.Usize) (group : prepare.shape.Group)
  (sieve : Array Std.U8 98#usize) (high : Slice Std.U32)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => prepare.deal.leaves_loop.body group sieve high iter1
      out1)
    (iter, out)

/-- [freshet::prepare::deal::leaves]:
    Source: 'freshet/src/prepare/deal.rs' -/
def _root_.freshet.prepare.deal.leaves
  (group : prepare.shape.Group) (shape : prepare.shape.Shape)
  (sieve : Array Std.U8 98#usize) (high : Slice Std.U32) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i ← prepare.shape.Shape.lots shape group
  let i1 ← prepare.shape.LEAF_LEN * i
  let out := alloc.vec.Vec.with_capacity Std.U8 i1
  let i2 ← prepare.shape.Shape.lots shape group
  let out1 ←
    prepare.deal.leaves_loop { start := 0#usize, «end» := i2 } group sieve high
      out
  let s := alloc.vec.Vec.deref out1
  ct.open_slice core.marker.CopyU8 s
  ok out1

/-- [freshet::prepare::deal::test_weights]:
    Source: 'freshet/src/prepare/deal.rs' -/
def _root_.freshet.prepare.deal.test_weights
  (group : prepare.shape.Group) (shape : prepare.shape.Shape)
  (sid : Array Std.U8 64#usize) (dealer1 : Std.U8) (front : Slice Std.U8) :
  Result ((alloc.vec.Vec Std.U32) × (alloc.vec.Vec Std.U32))
  := do
  let i ← prepare.shape.Shape.low shape group
  let i1 ← i - prepare.shape.LOW_TESTS
  let i2 ← prepare.values.weight_count i1 prepare.shape.CHUNK
  let low ← prepare.shape.LOW_TESTS * i2
  let i3 ← prepare.shape.Shape.high shape group
  let i4 ← i3 - prepare.shape.HIGH_TESTS
  let i5 ← prepare.shape.Group.width group
  let i6 ← prepare.values.weight_count i4 i5
  let high ← prepare.shape.HIGH_TESTS * i6
  let i7 ← low + high
  let all ← prepare.label.weights sid dealer1 front i7
  let s ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.U32)
      all { «end» := low }
  let v ← alloc.slice.Slice.to_vec core.clone.CloneU32 s
  let s1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
      Std.U32) all { start := low }
  let v1 ← alloc.slice.Slice.to_vec core.clone.CloneU32 s1
  ok (v, v1)

/-- [freshet::prepare::deal::receive]:
    Source: 'freshet/src/prepare/deal.rs' -/
def _root_.freshet.prepare.deal.receive
  (group : prepare.shape.Group) (shape : prepare.shape.Shape)
  (sid : Array Std.U8 64#usize) (i : Std.Usize) (l : Std.Usize)
  (header : Slice Std.U8) (parcel : Slice Std.U8)
  (seed : Array Std.U8 64#usize) :
  Result (core.result.Result (prepare.deal.Points × (Array Std.U8 98#usize) ×
    (Array Std.U8 98#usize)) Abort)
  := do
  let i1 ← prepare.shape.Group.scores_at group
  let s ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) header
      { start := i1 }
  let i2 ← prepare.shape.Group.scores group
  let r ← prepare.deal.values s i2
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i3 ← group.setting.f + 1#usize
    let cut ← prepare.shape.LOW_TESTS * i3
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
        Std.U32) val { «end» := cut }
    let v ← prepare.shape.Group.low_base group i
    let s2 := alloc.vec.Vec.deref v
    let expected ← prepare.deal.claimed s1 s2 l
    let s3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
        Std.U32) val { start := cut }
    let v1 ← prepare.shape.Group.high_base group i
    let s4 := alloc.vec.Vec.deref v1
    let v2 ← prepare.deal.claimed s3 s4 l
    let s5 := alloc.vec.Vec.deref v2
    let expected1 ←
      alloc.vec.Vec.extend_from_slice core.clone.CloneU32 expected s5
    let s6 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) parcel
        { «end» := prepare.shape.KEM_LEN }
    let a ← ext.unseal seed s6
    let secret ←
      zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 32#usize
        (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a
    let i4 ← prepare.shape.Shape.low shape group
    let i5 ← prepare.shape.Shape.high shape group
    let count ← i4 + i5
    let i6 ← lift (UScalar.cast .U8 i)
    let i7 ← lift (UScalar.cast .U8 l)
    let a1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) secret
    let v3 ← prepare.label.stream sid i6 i7 a1 count
    let all ←
      zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) v3
    let b ← prepare.shape.Group.streams group i l
    if b
    then
      let «at» ← prepare.shape.Shape.low shape group
      let i8 ← lift (UScalar.cast .U8 i)
      let i9 ← prepare.shape.Group.scores_at group
      let s7 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) header
          { «end» := i9 }
      let (low, high) ← prepare.deal.test_weights group shape sid i8 s7
      let v4 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U32.Insts.ZeroizeDefaultIsZeroes)) all
      let s8 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
          Std.U32) v4 { «end» := «at» }
      let s9 := alloc.vec.Vec.deref low
      let found ←
        prepare.values.masked_scores s8 prepare.shape.CHUNK
          prepare.shape.LOW_TESTS s9 (alloc.vec.Vec.new Std.U32)
      let v5 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U32.Insts.ZeroizeDefaultIsZeroes)) all
      let s10 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
          Std.U32) v5 { start := «at» }
      let i10 ← prepare.shape.Group.width group
      let s11 := alloc.vec.Vec.deref high
      let found1 ←
        prepare.values.masked_scores s10 i10 prepare.shape.HIGH_TESTS s11 found
      let i11 ← lift (UScalar.cast .U8 i)
      let i12 ← lift (UScalar.cast .U8 l)
      let a2 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes)) secret
      let a3 ← prepare.label.link sid i11 i12 a2
      let link ←
        zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 98#usize
          (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a3
      let i13 ← lift (UScalar.cast .U8 i)
      let i14 ← lift (UScalar.cast .U8 l)
      let a4 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes)) secret
      let a5 ← prepare.label.sieve sid i13 i14 a4
      let sieve ←
        zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 98#usize
          (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a5
      let a6 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (Array.Insts.ZeroizeZeroize 98#usize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes)) sieve
      let v6 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U32.Insts.ZeroizeDefaultIsZeroes)) all
      let s12 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
          Std.U32) v6 { start := «at» }
      let v7 ← prepare.deal.leaves group shape a6 s12
      let s13 := alloc.vec.Vec.deref v7
      let root ← prepare.label.root s13
      let i15 ← prepare.shape.Group.roots_at group
      let i16 ← l - 1#usize
      let i17 ← prepare.shape.LEAF_LEN * i16
      let place ← i15 + i17
      let s14 := alloc.vec.Vec.deref found1
      let s15 := alloc.vec.Vec.deref expected1
      let b1 ← prepare.values.same s14 s15
      if b1
      then
        let s16 ← lift (Array.to_slice root)
        let i18 ← place + prepare.shape.LEAF_LEN
        let s17 ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) header
            { start := place, «end» := i18 }
        let b2 ← range_keys.wire.equal s16 s17
        if b2
        then
          let v8 ←
            zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
              (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
              U32.Insts.ZeroizeDefaultIsZeroes)) all
          let s18 ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
              Std.U32) v8 { «end» := «at» }
          let v9 ← alloc.slice.Slice.to_vec core.clone.CloneU32 s18
          let v10 ←
            zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
              (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
              U32.Insts.ZeroizeDefaultIsZeroes)) all
          let s19 ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
              Std.U32) v10 { start := «at» }
          let v11 ← alloc.slice.Slice.to_vec core.clone.CloneU32 s19
          let a7 ←
            zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
              (Array.Insts.ZeroizeZeroize 98#usize (zeroize.Zeroize.Blanket
              U8.Insts.ZeroizeDefaultIsZeroes)) link
          let a8 ←
            zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
              (Array.Insts.ZeroizeZeroize 98#usize (zeroize.Zeroize.Blanket
              U8.Insts.ZeroizeDefaultIsZeroes)) sieve
          ok (core.result.Result.Ok ({ low := v9, high := v11 }, a7, a8))
        else ok (core.result.Result.Err Abort.Dealers)
      else ok (core.result.Result.Err Abort.Dealers)
    else
      let (v4, deref_mut_back) ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U32.Insts.ZeroizeDefaultIsZeroes)) all
      let (s7, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v4)
      let s8 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) parcel
          { start := prepare.shape.KEM_LEN }
      let r1 ← prepare.deal.values s8 count
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let s9 := alloc.vec.Vec.deref val1
        let s10 ← range_keys.share.add_values s7 s9
        let «at» ← prepare.shape.Shape.low shape group
        let i8 ← lift (UScalar.cast .U8 i)
        let i9 ← prepare.shape.Group.scores_at group
        let s11 ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) header
            { «end» := i9 }
        let (low, high) ← prepare.deal.test_weights group shape sid i8 s11
        let v5 := deref_mut_back1 s10
        let all1 := deref_mut_back v5
        let v6 ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
            (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
            U32.Insts.ZeroizeDefaultIsZeroes)) all1
        let s12 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
            Std.U32) v6 { «end» := «at» }
        let s13 := alloc.vec.Vec.deref low
        let found ←
          prepare.values.masked_scores s12 prepare.shape.CHUNK
            prepare.shape.LOW_TESTS s13 (alloc.vec.Vec.new Std.U32)
        let v7 ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
            (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
            U32.Insts.ZeroizeDefaultIsZeroes)) all1
        let s14 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
            Std.U32) v7 { start := «at» }
        let i10 ← prepare.shape.Group.width group
        let s15 := alloc.vec.Vec.deref high
        let found1 ←
          prepare.values.masked_scores s14 i10 prepare.shape.HIGH_TESTS s15
            found
        let i11 ← lift (UScalar.cast .U8 i)
        let i12 ← lift (UScalar.cast .U8 l)
        let a2 ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
            (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
            U8.Insts.ZeroizeDefaultIsZeroes)) secret
        let a3 ← prepare.label.link sid i11 i12 a2
        let link ←
          zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 98#usize
            (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a3
        let i13 ← lift (UScalar.cast .U8 i)
        let i14 ← lift (UScalar.cast .U8 l)
        let a4 ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
            (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
            U8.Insts.ZeroizeDefaultIsZeroes)) secret
        let a5 ← prepare.label.sieve sid i13 i14 a4
        let sieve ←
          zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 98#usize
            (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a5
        let a6 ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
            (Array.Insts.ZeroizeZeroize 98#usize (zeroize.Zeroize.Blanket
            U8.Insts.ZeroizeDefaultIsZeroes)) sieve
        let v8 ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
            (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
            U32.Insts.ZeroizeDefaultIsZeroes)) all1
        let s16 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
            Std.U32) v8 { start := «at» }
        let v9 ← prepare.deal.leaves group shape a6 s16
        let s17 := alloc.vec.Vec.deref v9
        let root ← prepare.label.root s17
        let i15 ← prepare.shape.Group.roots_at group
        let i16 ← l - 1#usize
        let i17 ← prepare.shape.LEAF_LEN * i16
        let place ← i15 + i17
        let s18 := alloc.vec.Vec.deref found1
        let s19 := alloc.vec.Vec.deref expected1
        let b1 ← prepare.values.same s18 s19
        if b1
        then
          let s20 ← lift (Array.to_slice root)
          let i18 ← place + prepare.shape.LEAF_LEN
          let s21 ←
            core.slice.index.Slice.index
              (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) header
              { start := place, «end» := i18 }
          let b2 ← range_keys.wire.equal s20 s21
          if b2
          then
            let v10 ←
              zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
                U32.Insts.ZeroizeDefaultIsZeroes)) all1
            let s22 ←
              alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
                Std.U32) v10 { «end» := «at» }
            let v11 ← alloc.slice.Slice.to_vec core.clone.CloneU32 s22
            let v12 ←
              zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
                U32.Insts.ZeroizeDefaultIsZeroes)) all1
            let s23 ←
              alloc.vec.Vec.index
                (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U32) v12
                { start := «at» }
            let v13 ← alloc.slice.Slice.to_vec core.clone.CloneU32 s23
            let a7 ←
              zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                (Array.Insts.ZeroizeZeroize 98#usize (zeroize.Zeroize.Blanket
                U8.Insts.ZeroizeDefaultIsZeroes)) link
            let a8 ←
              zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                (Array.Insts.ZeroizeZeroize 98#usize (zeroize.Zeroize.Blanket
                U8.Insts.ZeroizeDefaultIsZeroes)) sieve
            ok (core.result.Result.Ok ({ low := v11, high := v13 }, a7, a8))
          else ok (core.result.Result.Err Abort.Dealers)
        else ok (core.result.Result.Err Abort.Dealers)
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (prepare.deal.Points × (Array Std.U8 98#usize) × (Array Std.U8
          98#usize)) (core.convert.FromSame Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (prepare.deal.Points × (Array Std.U8 98#usize) × (Array Std.U8 98#usize))
      (core.convert.FromSame Abort) residual

/-- [freshet::prepare::deal::fresh_count]:
    Source: 'freshet/src/prepare/deal.rs' -/
def _root_.freshet.prepare.deal.fresh_count
  (group : prepare.shape.Group) (shape : prepare.shape.Shape) :
  Result Std.Usize
  := do
  let i ← prepare.shape.Shape.lots shape group
  let i1 ← i + 1#usize
  let i2 ← prepare.shape.SEED * i1
  let i3 ← prepare.shape.VIEW
  let i4 ← i3 * shape.views
  let i5 ← i2 + i4
  let i6 ← i5 + prepare.shape.LOW_TESTS
  let i7 ← prepare.shape.HIGH_TESTS * group.setting.slots
  i6 + i7

/-- [freshet::prepare::deal::{freshet::prepare::deal::Dealing}::new]: loop body 0:
    Source: 'freshet/src/prepare/deal.rs' -/
@[rust_loop_body]
def _root_.freshet.prepare.deal.Dealing.new_loop0.body
  (fresh : Slice Std.U32) (lots : Std.Usize) (width : Std.Usize)
  (opened : Std.Usize) (tail : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (high : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec Std.U32))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec (alloc.vec.Vec Std.U32)))) (zeroize.Zeroizing (alloc.vec.Vec
    (alloc.vec.Vec Std.U32))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done high)
  | some s =>
    let i ← opened + tail
    let i1 ← prepare.shape.HIGH_TESTS * s
    let «from» ← i + i1
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes))) high
    let (v1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec Std.U32)) v s
    let i2 ← width * lots
    let (s1, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeFromUsizeSlice
        Std.U32) v1 { start := i2 }
    let i3 ← «from» + prepare.shape.HIGH_TESTS
    let s2 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U32) fresh { start := «from», «end» := i3 }
    let s3 ← core.slice.Slice.copy_from_slice core.marker.CopyU32 s1 s2
    let v2 := index_mut_back1 s3
    let v3 := index_mut_back v2
    let high1 := deref_mut_back v3
    ok (cont (iter1, high1))

/-- [freshet::prepare::deal::{freshet::prepare::deal::Dealing}::new]: loop 0:
    Source: 'freshet/src/prepare/deal.rs' -/
@[rust_loop]
def _root_.freshet.prepare.deal.Dealing.new_loop0
  (iter : core.ops.range.Range Std.Usize) (fresh : Slice Std.U32)
  (lots : Std.Usize) (width : Std.Usize) (opened : Std.Usize)
  (tail : Std.Usize)
  (high : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec Std.U32))) :
  Result (zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec Std.U32)))
  := do
  loop
    (fun (iter1, high1) => prepare.deal.Dealing.new_loop0.body fresh lots width
      opened tail iter1 high1)
    (iter, high)

/-- [freshet::prepare::deal::{freshet::prepare::deal::Dealing}::new]: loop body 1:
    Source: 'freshet/src/prepare/deal.rs' -/
@[rust_loop_body]
def _root_.freshet.prepare.deal.Dealing.new_loop1.body
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (i4 : Std.Usize) (i5 : Std.Usize) (i6 : Std.U32) (i7 : Std.Usize)
  (a : Array Std.I32 6#usize) (v : alloc.vec.Vec Std.U32) (m : members.Members)
  (b : nilas.list.Basis) (shape : prepare.shape.Shape)
  (sid : Array Std.U8 64#usize) (dealer1 : Std.U8) (width : Std.Usize)
  (opened : Std.Usize) (key : zeroize.Zeroizing (Array Std.U8 51#usize))
  (iter : core.ops.range.Range Std.Usize) (zero : alloc.vec.Vec Std.U32)
  (high : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec Std.U32)))
  (digests : alloc.vec.Vec Std.U8) (back : alloc.vec.Vec Std.U8)
  (listed : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32) × (zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec Std.U32))) ×
    (alloc.vec.Vec Std.U8) × (alloc.vec.Vec Std.U8) × (alloc.vec.Vec Std.U8))
    ((alloc.vec.Vec Std.U32) × (zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec
    Std.U32))) × (alloc.vec.Vec Std.U8) × (alloc.vec.Vec Std.U8) ×
    (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (zero, high, digests, back, listed))
  | some a1 =>
    let s := alloc.vec.Vec.deref zero
    let i8 ← prepare.shape.SEED * a1
    let a2 ← range_keys.wire.seed_bytes s i8
    let seed ←
      zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 51#usize
        (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a2
    let a3 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 51#usize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) seed
    let s1 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a3 ()
    let (v1, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes))) high
    let (s2, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v1)
    let i9 ← width * a1
    let (formed, s3) ←
      prepare.lot.form
        {
          setting :=
            {
              n := i,
              f := i1,
              t := i2,
              slots := i3,
              degree := i4,
              groups := i5,
              bits := i6,
              span := i7,
              nonce_second := a,
              inverses := v
            },
          members := m,
          basis := b
        } shape sid dealer1 a1 s1 s2 i9
    let s4 := alloc.vec.Vec.deref formed.body
    let back1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 back s4
    let i10 ← prepare.shape.Shape.key_lots shape
    if a1 < i10
    then
      let s5 ← lift (Array.to_slice formed.digest)
      let digests1 ←
        alloc.vec.Vec.extend_from_slice core.clone.CloneU8 digests s5
      let i11 ← prepare.shape.SEED * a1
      let i12 ← opened + i11
      let i13 ← a1 + 1#usize
      let i14 ← prepare.shape.SEED * i13
      let i15 ← opened + i14
      let (s6, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
          Std.U32) zero { start := i12, «end» := i15 }
      let s7 := alloc.vec.Vec.deref formed.drawn.values
      let s8 ← core.slice.Slice.copy_from_slice core.marker.CopyU32 s6 s7
      let zero1 := index_mut_back s8
      let v2 := deref_mut_back1 s3
      let high1 := deref_mut_back v2
      ok (cont (iter1, zero1, high1, digests1, back1, listed))
    else
      let a4 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (Array.Insts.ZeroizeZeroize 51#usize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes)) key
      let s5 ←
        core.array.Array.index (core.ops.index.IndexSlice
          (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a4 ()
      let s6 ← lift (Array.to_slice formed.drawn.bytes)
      let a5 ← prepare.label.listed sid dealer1 a1 s5 s6
      let s7 ← lift (Array.to_slice a5)
      let listed1 ←
        alloc.vec.Vec.extend_from_slice core.clone.CloneU8 listed s7
      let v2 := deref_mut_back1 s3
      let high1 := deref_mut_back v2
      ok (cont (iter1, zero, high1, digests, back1, listed1))

/-- [freshet::prepare::deal::{freshet::prepare::deal::Dealing}::new]: loop 1:
    Source: 'freshet/src/prepare/deal.rs' -/
@[rust_loop]
def _root_.freshet.prepare.deal.Dealing.new_loop1
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (i4 : Std.Usize) (i5 : Std.Usize)
  (i6 : Std.U32) (i7 : Std.Usize) (a : Array Std.I32 6#usize)
  (v : alloc.vec.Vec Std.U32) (m : members.Members) (b : nilas.list.Basis)
  (shape : prepare.shape.Shape) (sid : Array Std.U8 64#usize)
  (dealer1 : Std.U8) (width : Std.Usize) (opened : Std.Usize)
  (zero : alloc.vec.Vec Std.U32)
  (high : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec Std.U32)))
  (key : zeroize.Zeroizing (Array Std.U8 51#usize))
  (digests : alloc.vec.Vec Std.U8) (back : alloc.vec.Vec Std.U8)
  (listed : alloc.vec.Vec Std.U8) :
  Result ((alloc.vec.Vec Std.U32) × (zeroize.Zeroizing (alloc.vec.Vec
    (alloc.vec.Vec Std.U32))) × (alloc.vec.Vec Std.U8) × (alloc.vec.Vec Std.U8)
    × (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, zero1, high1, digests1, back1, listed1) =>
      prepare.deal.Dealing.new_loop1.body i i1 i2 i3 i4 i5 i6 i7 a v m b shape
      sid dealer1 width opened key iter1 zero1 high1 digests1 back1 listed1)
    (iter, zero, high, digests, back, listed)

/-- [freshet::prepare::deal::{freshet::prepare::deal::Dealing}::new]:
    Source: 'freshet/src/prepare/deal.rs' -/
def _root_.freshet.prepare.deal.Dealing.new
  (group : prepare.shape.Group) (shape : prepare.shape.Shape)
  (sid : Array Std.U8 64#usize) (dealer1 : Std.U8) (fresh : Slice Std.U32) :
  Result prepare.deal.Dealing
  := do
  let lots ← prepare.shape.Shape.lots shape group
  let width ← prepare.shape.Group.width group
  let opened ← prepare.shape.Shape.openings_at shape group
  let master ← prepare.shape.Shape.master_at shape group
  let i ← prepare.shape.Shape.low shape group
  let zero ← alloc.vec.from_elem core.clone.CloneU32 0#u32 i
  let i1 := alloc.vec.Vec.len zero
  let tail ← i1 - master
  let (s, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.U32) zero { «end» := opened }
  let s1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.U32) fresh { «end» := opened }
  let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU32 s s1
  let zero1 := index_mut_back s2
  let (s3, index_mut_back1) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeFromUsizeSlice
      Std.U32) zero1 { start := master }
  let i2 ← opened + tail
  let s4 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      Std.U32) fresh { start := opened, «end» := i2 }
  let s5 ← core.slice.Slice.copy_from_slice core.marker.CopyU32 s3 s4
  let i3 ← prepare.shape.Shape.high shape group
  let v ← alloc.vec.from_elem core.clone.CloneU32 0#u32 i3
  let v1 ←
    alloc.vec.from_elem (core.clone.CloneallocvecVec core.clone.CloneU32) v
      group.setting.slots
  let high ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes))) v1
  let zero2 := index_mut_back1 s5
  let high1 ←
    prepare.deal.Dealing.new_loop0
      { start := 0#usize, «end» := group.setting.slots } fresh lots width
      opened tail high
  let s6 := alloc.vec.Vec.deref zero2
  let a ← range_keys.wire.seed_bytes s6 master
  let key ←
    zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 51#usize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a
  let i4 ← prepare.shape.OPENING_LEN * lots
  let listed := alloc.vec.Vec.with_capacity Std.U8 i4
  let (zero3, high2, digests, back, listed1) ←
    prepare.deal.Dealing.new_loop1 { start := 0#usize, «end» := lots }
      group.setting.n group.setting.f group.setting.t group.setting.slots
      group.setting.degree group.setting.groups group.setting.bits
      group.setting.span group.setting.nonce_second group.setting.inverses
      group.members group.basis shape sid dealer1 width opened zero2 high1 key
      (alloc.vec.Vec.new Std.U8) (alloc.vec.Vec.new Std.U8) listed
  let s7 := alloc.vec.Vec.deref listed1
  let back1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 back s7
  let s8 := alloc.vec.Vec.deref digests
  ct.open_slice core.marker.CopyU8 s8
  let s9 := alloc.vec.Vec.deref back1
  ct.open_slice core.marker.CopyU8 s9
  let i5 ← group.setting.f + 1#usize
  let v2 := alloc.vec.Vec.with_capacity (alloc.vec.Vec Std.U32) i5
  let low ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes))) v2
  let (v3, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes))) low
  let v4 ← alloc.vec.Vec.push v3 zero3
  let low1 := deref_mut_back v4
  ok { low := low1, high := high2, digests, back := back1 }

/-- [freshet::prepare::deal::{freshet::prepare::deal::Dealing}::add_stream]:
    Source: 'freshet/src/prepare/deal.rs' -/
def _root_.freshet.prepare.deal.Dealing.add_stream
  (self : prepare.deal.Dealing) (stream : alloc.vec.Vec Std.U32) :
  Result prepare.deal.Dealing
  := do
  let v ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes))) self.low
  let v1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
      Std.U32)) v 0#usize
  let «at» := alloc.vec.Vec.len v1
  let (v2, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes))) self.high
  let s ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
      Std.U32) stream { start := «at» }
  let v3 ← alloc.slice.Slice.to_vec core.clone.CloneU32 s
  let v4 ← alloc.vec.Vec.push v2 v3
  let (v5, deref_mut_back1) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes))) self.low
  let s1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.U32)
      stream { «end» := «at» }
  let v6 ← alloc.slice.Slice.to_vec core.clone.CloneU32 s1
  let v7 ← alloc.vec.Vec.push v5 v6
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes) stream
  let z := deref_mut_back1 v7
  let z1 := deref_mut_back v4
  ok { self with low := z, high := z1 }

/-- [freshet::prepare::deal::{freshet::prepare::deal::Dealing}::points]:
    Source: 'freshet/src/prepare/deal.rs' -/
def _root_.freshet.prepare.deal.Dealing.points
  (self : prepare.deal.Dealing) (group : prepare.shape.Group)
  (dealer1 : Std.Usize) (l : Std.Usize) :
  Result prepare.deal.Points
  := do
  let v ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes))) self.low
  let s := alloc.vec.Vec.deref v
  let v1 ← prepare.shape.Group.low_base group dealer1
  let s1 := alloc.vec.Vec.deref v1
  let i ← lift (UScalar.cast .U32 l)
  let v2 ← range_keys.share.lagrange s1 i
  let s2 := alloc.vec.Vec.deref v2
  let v3 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes))) self.low
  let v4 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
      Std.U32)) v3 0#usize
  let i1 := alloc.vec.Vec.len v4
  let low ← range_keys.share.blend s s2 0#usize i1
  let v5 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes))) self.high
  let s3 := alloc.vec.Vec.deref v5
  let v6 ← prepare.shape.Group.high_base group dealer1
  let s4 := alloc.vec.Vec.deref v6
  let i2 ← lift (UScalar.cast .U32 l)
  let v7 ← range_keys.share.lagrange s4 i2
  let s5 := alloc.vec.Vec.deref v7
  let v8 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes))) self.high
  let v9 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
      Std.U32)) v8 0#usize
  let i3 := alloc.vec.Vec.len v9
  let high ← range_keys.share.blend s3 s5 0#usize i3
  ok { low, high }

/-- [freshet::prepare::deal::{freshet::prepare::deal::Dealing}::close]: loop body 0:
    Source: 'freshet/src/prepare/deal.rs' -/
@[rust_loop_body]
def _root_.freshet.prepare.deal.Dealing.close_loop0.body
  (z : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec Std.U32)))
  (low : alloc.vec.Vec Std.U32) (iter : core.ops.range.Range Std.Usize)
  (all : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done all)
  | some j =>
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes))) z
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U32)) v j
    let s := alloc.vec.Vec.deref v1
    let s1 := alloc.vec.Vec.deref low
    let all1 ←
      prepare.values.masked_scores s prepare.shape.CHUNK
        prepare.shape.LOW_TESTS s1 all
    ok (cont (iter1, all1))

/-- [freshet::prepare::deal::{freshet::prepare::deal::Dealing}::close]: loop 0:
    Source: 'freshet/src/prepare/deal.rs' -/
@[rust_loop]
def _root_.freshet.prepare.deal.Dealing.close_loop0
  (iter : core.ops.range.Range Std.Usize)
  (z : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec Std.U32)))
  (low : alloc.vec.Vec Std.U32) (all : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, all1) => prepare.deal.Dealing.close_loop0.body z low iter1
      all1)
    (iter, all)

/-- [freshet::prepare::deal::{freshet::prepare::deal::Dealing}::close]: loop body 1:
    Source: 'freshet/src/prepare/deal.rs' -/
@[rust_loop_body]
def _root_.freshet.prepare.deal.Dealing.close_loop1.body
  (z : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec Std.U32)))
  (group : prepare.shape.Group) (high : alloc.vec.Vec Std.U32)
  (iter : core.ops.range.Range Std.Usize) (all : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done all)
  | some j =>
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes))) z
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U32)) v j
    let s := alloc.vec.Vec.deref v1
    let i ← prepare.shape.Group.width group
    let s1 := alloc.vec.Vec.deref high
    let all1 ← prepare.values.masked_scores s i prepare.shape.HIGH_TESTS s1 all
    ok (cont (iter1, all1))

/-- [freshet::prepare::deal::{freshet::prepare::deal::Dealing}::close]: loop 1:
    Source: 'freshet/src/prepare/deal.rs' -/
@[rust_loop]
def _root_.freshet.prepare.deal.Dealing.close_loop1
  (iter : core.ops.range.Range Std.Usize)
  (z : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec Std.U32)))
  (group : prepare.shape.Group) (high : alloc.vec.Vec Std.U32)
  (all : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, all1) => prepare.deal.Dealing.close_loop1.body z group high
      iter1 all1)
    (iter, all)

/-- [freshet::prepare::deal::{freshet::prepare::deal::Dealing}::close]:
    Source: 'freshet/src/prepare/deal.rs' -/
def _root_.freshet.prepare.deal.Dealing.close
  (self : prepare.deal.Dealing) (group : prepare.shape.Group)
  (shape : prepare.shape.Shape) (sid : Array Std.U8 64#usize)
  (dealer1 : Std.U8) (header : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let s := alloc.vec.Vec.deref header
  let (low, high) ← prepare.deal.test_weights group shape sid dealer1 s
  let v ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes))) self.low
  let i := alloc.vec.Vec.len v
  let all ←
    prepare.deal.Dealing.close_loop0 { start := 0#usize, «end» := i } 
      self.low low (alloc.vec.Vec.new Std.U32)
  let v1 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes))) self.high
  let i1 := alloc.vec.Vec.len v1
  let all1 ←
    prepare.deal.Dealing.close_loop1 { start := 0#usize, «end» := i1 }
      self.high group high all
  let s1 := alloc.vec.Vec.deref all1
  ct.open_slice core.marker.CopyU32 s1
  let s2 := alloc.vec.Vec.deref all1
  range_keys.wire.put_values header s2

/-- [freshet::prepare::deal::parcel]:
    Source: 'freshet/src/prepare/deal.rs' -/
def _root_.freshet.prepare.deal.parcel
  (ciphertext : Slice Std.U8) (points : prepare.deal.Points)
  (stream : alloc.vec.Vec Std.U32) (streams : Bool) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let out ← alloc.slice.Slice.to_vec core.clone.CloneU8 ciphertext
  let out1 ←
    if streams
    then ok out
    else
      do
      let i := alloc.vec.Vec.len points.low
      let i1 := alloc.vec.Vec.len points.high
      let i2 ← i + i1
      let item := alloc.vec.Vec.with_capacity Std.U32 i2
      let s := alloc.vec.Vec.deref points.low
      let item1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU32 item s
      let s1 := alloc.vec.Vec.deref points.high
      let item2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU32 item1 s1
      let (s2, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut item2)
      let s3 := alloc.vec.Vec.deref stream
      let s4 ← range_keys.share.sub_values s2 s3
      let item3 := deref_mut_back s4
      let s5 := alloc.vec.Vec.deref item3
      ct.open_slice core.marker.CopyU32 s5
      let s6 := alloc.vec.Vec.deref item3
      range_keys.wire.put_values out s6
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes) stream
  ok out1

end freshet
