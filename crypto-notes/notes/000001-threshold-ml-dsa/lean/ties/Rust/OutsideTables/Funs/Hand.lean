-- Written by code/translate.sh from the crate outside-tables. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.OutsideTables.Types
import Rust.OutsideTables.Ext
import Rust.MoulinCore.Models.Hash
import Rust.OutsideTables.Funs.Forms
import Rust.OutsideTables.Funs.Four
import Rust.OutsideTables.Funs.Key
import Rust.OutsideTables.Funs.Profile
import Rust.OutsideTables.Funs.Rule
import Rust.OutsideTables.Funs.Streams
import Rust.OutsideTables.Funs.View
import Rust.OutsideTables.Funs.ZeroizeSrcLib
import Rust.Std.Extra.FlattenedMut
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace outside_tables

variable [X : Ext]

/-- [outside_tables::hand::bytes]:
    Source: 'outside-tables/src/hand.rs' -/
def _root_.outside_tables.hand.bytes (lens : Array Std.Usize 2#usize) : Result Std.Usize := do
  let i ← Array.index_usize lens 0#usize
  let i1 ← seed_engine.wire.bytes i 49#usize
  let i2 ← Array.index_usize lens 1#usize
  let i3 ← 32#usize * i2
  i1 + i3

/-- [outside_tables::hand::take]: loop body 0:
    Source: 'outside-tables/src/hand.rs' -/
@[rust_loop_body]
def _root_.outside_tables.hand.take_loop.body
  (b : Slice Std.U8) («at» : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (k : alloc.vec.Vec seed_engine.k.K) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    seed_engine.k.K)) (alloc.vec.Vec seed_engine.k.K))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done k)
  | some i =>
    let i1 ← 32#usize * i
    let i2 ← «at» + i1
    let i3 ← i + 1#usize
    let i4 ← 32#usize * i3
    let i5 ← «at» + i4
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) b { start := i2, «end» := i5 }
    let k1 ← seed_engine.k.K.decode s
    let k2 ← alloc.vec.Vec.push k k1
    ok (cont (iter1, k2))

/-- [outside_tables::hand::take]: loop 0:
    Source: 'outside-tables/src/hand.rs' -/
@[rust_loop]
def _root_.outside_tables.hand.take_loop
  (iter : core.ops.range.Range Std.Usize) (b : Slice Std.U8) («at» : Std.Usize)
  (k : alloc.vec.Vec seed_engine.k.K) :
  Result (alloc.vec.Vec seed_engine.k.K)
  := do
  loop
    (fun (iter1, k1) => hand.take_loop.body b «at» iter1 k1)
    (iter, k)

/-- [outside_tables::hand::take]:
    Source: 'outside-tables/src/hand.rs' -/
def _root_.outside_tables.hand.take
  (b : Slice Std.U8) (lens : Array Std.Usize 2#usize) :
  Result (core.result.Result forms.Both seed_engine.Abort)
  := do
  let i ← Array.index_usize lens 0#usize
  let «at» ← seed_engine.wire.bytes i 49#usize
  let i1 ← Array.index_usize lens 1#usize
  let k := alloc.vec.Vec.with_capacity seed_engine.k.K i1
  let i2 := Slice.len b
  let i3 ← hand.bytes lens
  if i2 != i3
  then ok (core.result.Result.Err seed_engine.Abort.Malformed)
  else
    let i4 ← Array.index_usize lens 1#usize
    let k1 ← hand.take_loop { start := 0#usize, «end» := i4 } b «at» k
    let s ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) b
        { «end» := «at» }
    let i5 ← Array.index_usize lens 0#usize
    let r ← seed_engine.large.take s i5
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      ok (core.result.Result.Ok { p := val, k := k1 })
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        forms.Both (core.convert.FromSame seed_engine.Abort) residual

/-- [outside_tables::hand::put]: loop body 0:
    Source: 'outside-tables/src/hand.rs' -/
@[rust_loop_body]
def _root_.outside_tables.hand.put_loop.body
  (v : alloc.vec.Vec seed_engine.k.K) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let k ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        seed_engine.k.K) v i
    let out1 ← seed_engine.k.K.encode k out
    ok (cont (iter1, out1))

/-- [outside_tables::hand::put]: loop 0:
    Source: 'outside-tables/src/hand.rs' -/
@[rust_loop]
def _root_.outside_tables.hand.put_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec seed_engine.k.K)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => hand.put_loop.body v iter1 out1)
    (iter, out)

/-- [outside_tables::hand::put]:
    Source: 'outside-tables/src/hand.rs' -/
def _root_.outside_tables.hand.put
  (x : forms.Both) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let s := alloc.vec.Vec.deref x.p
  ct.open_slice core.marker.CopyU64 s
  let s1 := alloc.vec.Vec.deref x.p
  let out1 ← seed_engine.wire.put_wide out s1 49#usize
  let i := alloc.vec.Vec.len x.k
  hand.put_loop { start := 0#usize, «end» := i } x.k out1

/-- [outside_tables::hand::add_products]:
    Source: 'outside-tables/src/hand.rs' -/
def _root_.outside_tables.hand.add_products
  (p : profile.Profile) (p1 : ((Slice Std.Usize) × Std.Usize))
  (b : Slice Std.U8) (out : forms.Both) :
  Result ((core.result.Result Unit seed_engine.Abort) × forms.Both)
  := do
  let (all, a) := p1
  let b1 ← core.slice.Slice.is_empty b
  if b1
  then ok (core.result.Result.Ok (), out)
  else
    let a1 ← forms.KEY_PRODUCTS
    let r ← hand.take b a1
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let i ← profile.set all
      let p2 ← streams.weight p i a 0#usize
      let out1 ← forms.Both.add out val p2
      ok (core.result.Result.Ok (), out1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame seed_engine.Abort) residual
      ok (r1, out)

/-- [outside_tables::hand::scaled]: loop body 0:
    Source: 'outside-tables/src/hand.rs' -/
@[rust_loop_body]
def _root_.outside_tables.hand.scaled_loop.body
  (x : Slice Std.U32) (weight : Std.U32)
  (iter : core.ops.range.Range Std.Usize) («to» : Slice Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U32))
    (Slice Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «to»)
  | some i =>
    let i1 ← Slice.index_usize «to» i
    let i2 ← Slice.index_usize x i
    let i3 ← mldsa.ring.mul i2 weight
    let i4 ← mldsa.ring.add i1 i3
    let s ← Slice.update «to» i i4
    ok (cont (iter1, s))

/-- [outside_tables::hand::scaled]: loop 0:
    Source: 'outside-tables/src/hand.rs' -/
@[rust_loop]
def _root_.outside_tables.hand.scaled_loop
  (iter : core.ops.range.Range Std.Usize) (x : Slice Std.U32)
  (weight : Std.U32) («to» : Slice Std.U32) :
  Result (Slice Std.U32)
  := do
  loop
    (fun (iter1, to1) => hand.scaled_loop.body x weight iter1 to1)
    (iter, «to»)

/-- [outside_tables::hand::scaled]:
    Source: 'outside-tables/src/hand.rs' -/
def _root_.outside_tables.hand.scaled
  (x : Slice Std.U32) (weight : Std.U32) («to» : Slice Std.U32) :
  Result (Slice Std.U32)
  := do
  let i := Slice.len x
  hand.scaled_loop { start := 0#usize, «end» := i } x weight «to»

/-- [outside_tables::hand::add_wires]:
    Source: 'outside-tables/src/hand.rs' -/
def _root_.outside_tables.hand.add_wires
  (p : profile.Profile) (p1 : ((Slice Std.Usize) × Std.Usize))
  (b : Slice Std.U8) (out : forms.Enrolled) :
  Result ((core.result.Result Unit seed_engine.Abort) × forms.Enrolled)
  := do
  let (first, a) := p1
  let b1 ← core.slice.Slice.is_empty b
  if b1
  then ok (core.result.Result.Ok (), out)
  else
    let s ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) b
        { «end» := 3680#usize }
    let i ← Array.index_usize frazil.profile.PLACES 0#usize
    let r ← seed_engine.wire.take_residues s i
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let s1 := alloc.vec.Vec.deref val
      let i1 ← profile.set first
      let i2 ← seed_engine.fq.lagrange_at i1 a 1#usize
      let (s2, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut out.s1)
      let s3 ← hand.scaled s1 i2 s2
      let s4 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) b
          { start := 3680#usize }
      let a1 ← forms.KEY_WIRES
      let r1 ← hand.take s4 a1
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let i3 ← profile.set first
        let p2 ← streams.weight p i3 a 0#usize
        let b2 ← forms.Both.add out.wires val1 p2
        let v := deref_mut_back s3
        ok (core.result.Result.Ok (), { out with s1 := v, wires := b2 })
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            Unit (core.convert.FromSame seed_engine.Abort) residual
        let v := deref_mut_back s3
        ok (r2, { out with s1 := v })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame seed_engine.Abort) residual
      ok (r1, out)

/-- [outside_tables::hand::enrolled_by]:
    Source: 'outside-tables/src/hand.rs' -/
def _root_.outside_tables.hand.enrolled_by
  (before : core.result.Result Unit seed_engine.Abort) (p : profile.Profile)
  (p1 : ((Slice Std.Usize) × Std.Usize)) (b : Slice Std.U8)
  (out : forms.Enrolled) :
  Result ((core.result.Result Unit seed_engine.Abort) × forms.Enrolled)
  := do
  let (all, a) := p1
  let cf ← core.result.Result.Insts.CoreOpsTry.branch before
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let i ← profile.Profile.keepers p
    let first ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.Usize) all
        { «end» := i }
    let b1 ← core.slice.Slice.contains core.cmp.PartialEqUsize first a
    let i1 ← lift (UScalar.cast_fromBool .Usize b1)
    let a1 ← forms.KEY_WIRES
    let i2 ← hand.bytes a1
    let i3 ← 3680#usize + i2
    let «at» ← i1 * i3
    let i4 := Slice.len b
    let b2 ← core.slice.Slice.contains core.cmp.PartialEqUsize all a
    let i5 ← lift (UScalar.cast_fromBool .Usize b2)
    let a2 ← forms.KEY_PRODUCTS
    let i6 ← hand.bytes a2
    let i7 ← i5 * i6
    let i8 ← «at» + i7
    if i4 != i8
    then ok (core.result.Result.Err seed_engine.Abort.Malformed, out)
    else
      let s ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) b
          { «end» := «at» }
      let (r, out1) ← hand.add_wires p (first, a) s out
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let s1 ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) b
            { start := «at» }
        let (r1, b3) ← hand.add_products p p1 s1 out1.products
        ok (r1, { out1 with products := b3 })
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r1 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            Unit (core.convert.FromSame seed_engine.Abort) residual
        ok (r1, out1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame seed_engine.Abort) residual
    ok (r, out)

/-- [outside_tables::hand::enrolled]: loop body 0:
    Source: 'outside-tables/src/hand.rs' -/
@[rust_loop_body]
def _root_.outside_tables.hand.enrolled_loop.body
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (p : frazil.profile.Profile) (a : Array Std.Usize 2#usize) (i4 : Std.Usize)
  (messages : Slice (alloc.vec.Vec Std.U8)) (all : alloc.vec.Vec Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : forms.Enrolled)
  (result : core.result.Result Unit seed_engine.Abort) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × forms.Enrolled ×
    (core.result.Result Unit seed_engine.Abort)) (forms.Enrolled ×
    (core.result.Result Unit seed_engine.Abort)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, result))
  | some a1 =>
    let s := alloc.vec.Vec.deref all
    let v ← Slice.index_usize messages a1
    let s1 := alloc.vec.Vec.deref v
    let (result1, out1) ←
      hand.enrolled_by result
        {
          m := i,
          h := i1,
          n := i2,
          t := i3,
          inner := p,
          makers := a,
          digits := i4
        } (s, a1) s1 out
    ok (cont (iter1, out1, result1))

/-- [outside_tables::hand::enrolled]: loop 0:
    Source: 'outside-tables/src/hand.rs' -/
@[rust_loop]
def _root_.outside_tables.hand.enrolled_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (p : frazil.profile.Profile)
  (a : Array Std.Usize 2#usize) (i4 : Std.Usize)
  (messages : Slice (alloc.vec.Vec Std.U8)) (all : alloc.vec.Vec Std.Usize)
  (out : forms.Enrolled) (result : core.result.Result Unit seed_engine.Abort) :
  Result (forms.Enrolled × (core.result.Result Unit seed_engine.Abort))
  := do
  loop
    (fun (iter1, out1, result1) => hand.enrolled_loop.body i i1 i2 i3 p a i4
      messages all iter1 out1 result1)
    (iter, out, result)

/-- [outside_tables::hand::enrolled]:
    Source: 'outside-tables/src/hand.rs' -/
def _root_.outside_tables.hand.enrolled
  (p : profile.Profile) (signers : Std.U64)
  (messages : Slice (alloc.vec.Vec Std.U8)) :
  Result (core.result.Result forms.Enrolled seed_engine.Abort)
  := do
  let all ← profile.Profile.enrollers p signers
  let a ← forms.KEY_WIRES
  let wires ← forms.Both.zeros a
  let a1 ← forms.KEY_PRODUCTS
  let products ← forms.Both.zeros a1
  let i ← Array.index_usize frazil.profile.PLACES 0#usize
  let v ← alloc.vec.from_elem core.clone.CloneU32 0#u32 i
  let i1 := Slice.len messages
  if i1 != p.m
  then ok (core.result.Result.Err seed_engine.Abort.Order)
  else
    let (out, result) ←
      hand.enrolled_loop { start := 0#usize, «end» := p.m } p.m p.h p.n 
        p.t p.inner p.makers p.digits messages all { s1 := v, wires, products }
        (core.result.Result.Ok ())
    let cf ← core.result.Result.Insts.CoreOpsTry.branch result
    match cf with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      ok (core.result.Result.Ok out)
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        forms.Enrolled (core.convert.FromSame seed_engine.Abort) residual

/-- [outside_tables::hand::commitment]: loop body 0:
    Source: 'outside-tables/src/hand.rs' -/
@[rust_loop_body]
def _root_.outside_tables.hand.commitment_loop.body
  (p : profile.Profile) (iter : core.ops.range.Range Std.Usize)
  (digits : Slice Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U32))
    (Slice Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done digits)
  | some i =>
    let i1 ← Slice.index_usize digits i
    let i2 ← 1#u32 <<< p.digits
    let i3 ← i2 - 1#u32
    let i4 ← lift (i1 &&& i3)
    let i5 ← lift (UScalar.cast .U64 i4)
    let i6 ← 2#u64 * i5
    let i7 ← Array.index_usize p.makers 1#usize
    let i8 ← lift (UScalar.cast .U64 i7)
    let twice ← i6 + i8
    let i9 ← lift (UScalar.cast .U64 mldsa.ring.Q)
    let i10 ← i9 * twice
    let i11 ← 1#u64 <<< p.digits
    let i12 ← i10 + i11
    let i13 ← p.digits + 1#usize
    let i14 ← i12 >>> i13
    let i15 ← mldsa.ring.reduce i14
    let s ← Slice.update digits i i15
    ok (cont (iter1, s))

/-- [outside_tables::hand::commitment]: loop 0:
    Source: 'outside-tables/src/hand.rs' -/
@[rust_loop]
def _root_.outside_tables.hand.commitment_loop
  (iter : core.ops.range.Range Std.Usize) (p : profile.Profile)
  (digits : Slice Std.U32) :
  Result (Slice Std.U32)
  := do
  loop
    (fun (iter1, digits1) => hand.commitment_loop.body p iter1 digits1)
    (iter, digits)

/-- [outside_tables::hand::commitment]:
    Source: 'outside-tables/src/hand.rs' -/
def _root_.outside_tables.hand.commitment
  (p : profile.Profile) (digits : Slice Std.U32) :
  Result ((alloc.vec.Vec Std.U16) × (Slice Std.U32))
  := do
  let i ← Array.index_usize frazil.profile.PLACES 1#usize
  let digits1 ← hand.commitment_loop { start := 0#usize, «end» := i } p digits
  let v ← frazil.view.phases digits1
  ok (v, digits1)

/-- [outside_tables::hand::blank]: loop body 0:
    Source: 'outside-tables/src/hand.rs' -/
@[rust_loop_body]
def _root_.outside_tables.hand.blank_loop0.body
  (n : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec hand.Kept) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    hand.Kept)) (alloc.vec.Vec hand.Kept))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some _ =>
    let v1 ← alloc.vec.from_elem core.clone.CloneU64 0#u64 256#usize
    let v2 ← alloc.vec.from_elem core.clone.CloneU64 0#u64 1024#usize
    let i ← 2#usize * n
    let wraps ← forms.Both.zeros (Array.make 2#usize [ 0#usize, i ])
    let i1 ← Array.index_usize frazil.profile.PLACES 0#usize
    let v3 ← alloc.vec.from_elem core.clone.CloneU32 0#u32 i1
    let i2 ← 64#usize * n
    let v4 ← alloc.vec.from_elem core.clone.CloneU8 0#u8 i2
    let v5 ←
      alloc.vec.Vec.push v
        ({
           y := v3,
           w := (alloc.vec.Vec.new Std.U16),
           u := (Array.make 2#usize [ v1, v2 ]),
           wraps,
           shown := v4
         } : hand.Kept)
    ok (cont (iter1, v5))

/-- [outside_tables::hand::blank]: loop 0:
    Source: 'outside-tables/src/hand.rs' -/
@[rust_loop]
def _root_.outside_tables.hand.blank_loop0
  (iter : core.ops.range.Range Std.Usize) (n : Std.Usize)
  (v : alloc.vec.Vec hand.Kept) :
  Result (alloc.vec.Vec hand.Kept)
  := do
  loop
    (fun (iter1, v1) => hand.blank_loop0.body n iter1 v1)
    (iter, v)

/-- [outside_tables::hand::blank]: loop body 1:
    Source: 'outside-tables/src/hand.rs' -/
@[rust_loop_body]
def _root_.outside_tables.hand.blank_loop1.body
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (p : frazil.profile.Profile) (a : Array Std.Usize 2#usize) (i4 : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array forms.Both 2#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    forms.Both 2#usize))) (alloc.vec.Vec (Array forms.Both 2#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some _ =>
    let a1 ←
      profile.Profile.wires
        {
          m := i,
          h := i1,
          n := i2,
          t := i3,
          inner := p,
          makers := a,
          digits := i4
        }
    let b ← forms.Both.zeros a1
    let a2 ←
      profile.Profile.products
        {
          m := i,
          h := i1,
          n := i2,
          t := i3,
          inner := p,
          makers := a,
          digits := i4
        }
    let b1 ← forms.Both.zeros a2
    let v1 ←
      alloc.vec.Vec.push v (Array.make 2#usize [ b, b1 ] : Array forms.Both
        2#usize)
    ok (cont (iter1, v1))

/-- [outside_tables::hand::blank]: loop 1:
    Source: 'outside-tables/src/hand.rs' -/
@[rust_loop]
def _root_.outside_tables.hand.blank_loop1
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (p : frazil.profile.Profile)
  (a : Array Std.Usize 2#usize) (i4 : Std.Usize)
  (v : alloc.vec.Vec (Array forms.Both 2#usize)) :
  Result (alloc.vec.Vec (Array forms.Both 2#usize))
  := do
  loop
    (fun (iter1, v1) => hand.blank_loop1.body i i1 i2 i3 p a i4 iter1 v1)
    (iter, v)

/-- [outside_tables::hand::blank]:
    Source: 'outside-tables/src/hand.rs' -/
def _root_.outside_tables.hand.blank
  (p : profile.Profile) (order1 : order.Order) : Result hand.Handed := do
  let n ← profile.Profile.keepers p
  let attempts ← Array.index_usize order1.counts 0#usize
  let kits ← Array.index_usize order1.counts 1#usize
  let coins ← Array.index_usize order1.counts 2#usize
  let i ← 64#usize * n
  let v ← alloc.vec.from_elem core.clone.CloneU8 0#u8 i
  let coins1 ←
    alloc.vec.from_elem (core.clone.CloneallocvecVec core.clone.CloneU8) v
      coins
  let v1 := alloc.vec.Vec.with_capacity (alloc.vec.Vec Std.U8) p.m
  let v2 ←
    hand.blank_loop0 { start := 0#usize, «end» := attempts } n
      (alloc.vec.Vec.new hand.Kept)
  let v3 ←
    hand.blank_loop1 { start := 0#usize, «end» := kits } p.m p.h p.n 
      p.t p.inner p.makers p.digits (alloc.vec.Vec.new (Array forms.Both
      2#usize))
  ok { attempts := v2, kits := v3, coins := coins1, macs := v1 }

/-- [outside_tables::hand::add_shown]:
    Source: 'outside-tables/src/hand.rs' -/
def _root_.outside_tables.hand.add_shown
  (p : profile.Profile) (t : (Std.Usize × Std.Usize × Std.Usize))
  (b : Slice Std.U8) («at» : Std.Usize) («to» : Slice Std.U8) :
  Result (Std.Usize × (Slice Std.U8))
  := do
  let (turn, index, a) := t
  let i ← a + p.m
  let i1 ← turn + index
  let i2 ← i1 % p.m
  let i3 ← i - i2
  let place ← i3 % p.m
  let i4 ← profile.Profile.keepers p
  if place < i4
  then
    let i5 ← 64#usize * place
    let i6 ← place + 1#usize
    let i7 ← 64#usize * i6
    let (s, index_mut_back) ←
      core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) «to»
        { start := i5, «end» := i7 }
    let i8 ← «at» + 64#usize
    let s1 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) b { start := «at», «end» := i8 }
    let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
    let at1 ← «at» + 64#usize
    let to1 := index_mut_back s2
    ok (at1, to1)
  else ok («at», «to»)

/-- [outside_tables::hand::add_kits]: loop body 0:
    Source: 'outside-tables/src/hand.rs' -/
@[rust_loop_body]
def _root_.outside_tables.hand.add_kits_loop.body
  (p : profile.Profile) (a : Std.Usize) (side : Std.Usize)
  (senders : Slice Std.Usize) (x : forms.Both)
  (iter : core.ops.range.Range Std.Usize)
  (kits : Slice (Array forms.Both 2#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array
    forms.Both 2#usize))) (Slice (Array forms.Both 2#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done kits)
  | some s =>
    let (a1, index_mut_back) ← Slice.index_mut_usize kits s
    let (b, index_mut_back1) ← Array.index_mut_usize a1 side
    let i ← profile.set senders
    let p1 ← streams.weight p i a s
    let b1 ← forms.Both.add b x p1
    let a2 := index_mut_back1 b1
    let s1 := index_mut_back a2
    ok (cont (iter1, s1))

/-- [outside_tables::hand::add_kits]: loop 0:
    Source: 'outside-tables/src/hand.rs' -/
@[rust_loop]
def _root_.outside_tables.hand.add_kits_loop
  (iter : core.ops.range.Range Std.Usize) (p : profile.Profile) (a : Std.Usize)
  (side : Std.Usize) (kits : Slice (Array forms.Both 2#usize))
  (senders : Slice Std.Usize) (x : forms.Both) :
  Result (Slice (Array forms.Both 2#usize))
  := do
  loop
    (fun (iter1, kits1) => hand.add_kits_loop.body p a side senders x iter1
      kits1)
    (iter, kits)

/-- [outside_tables::hand::add_kits]:
    Source: 'outside-tables/src/hand.rs' -/
def _root_.outside_tables.hand.add_kits
  (p : profile.Profile) (p1 : ((Slice Std.Usize) × Std.Usize))
  (b : Slice Std.U8) (p2 : (Std.Usize × (Array Std.Usize 2#usize)))
  (kits : Slice (Array forms.Both 2#usize)) :
  Result ((core.result.Result Unit seed_engine.Abort) × (Slice (Array
    forms.Both 2#usize)))
  := do
  let (senders, a) := p1
  let (side, lens) := p2
  let b1 ← core.slice.Slice.is_empty b
  if b1
  then ok (core.result.Result.Ok (), kits)
  else
    let r ← hand.take b lens
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let i := Slice.len kits
      let kits1 ←
        hand.add_kits_loop { start := 0#usize, «end» := i } p a side kits
          senders val
      ok (core.result.Result.Ok (), kits1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame seed_engine.Abort) residual
      ok (r1, kits)

/-- [outside_tables::hand::sizes]:
    Source: 'outside-tables/src/hand.rs' -/
def _root_.outside_tables.hand.sizes
  (p : profile.Profile) (turn : Std.Usize) (y : Std.Usize) (a : Std.Usize) :
  Result (Array Std.Usize 7#usize)
  := do
  let makers ← profile.Profile.makers_of p turn y
  let v ← profile.Profile.senders p turn y
  let s := alloc.vec.Vec.deref v
  let b ← core.slice.Slice.contains core.cmp.PartialEqUsize s a
  let sends ← lift (UScalar.cast_fromBool .Usize b)
  let s1 := alloc.vec.Vec.deref makers
  let b1 ← core.slice.Slice.contains core.cmp.PartialEqUsize s1 a
  let i ← Array.index_usize p.makers 0#usize
  let s2 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.Usize) makers { «end» := i }
  let b2 ← core.slice.Slice.contains core.cmp.PartialEqUsize s2 a
  let i1 ← profile.Profile.keepers p
  let s3 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.Usize) makers { «end» := i1 }
  let b3 ← core.slice.Slice.contains core.cmp.PartialEqUsize s3 a
  let b4 ← Array.index_usize (Array.make 3#usize [ b1, b2, b3 ]) 0#usize
  let i2 ← lift (UScalar.cast_fromBool .Usize b4)
  let i3 ← Array.index_usize frazil.profile.PLACES 1#usize
  let i4 ← seed_engine.wire.bytes i3 p.digits
  let i5 ← i2 * i4
  let b5 ← Array.index_usize (Array.make 3#usize [ b1, b2, b3 ]) 1#usize
  let i6 ← lift (UScalar.cast_fromBool .Usize b5)
  let i7 ← i6 * 3680#usize
  let i8 ← profile.Profile.rows p
  let i9 ← hand.bytes (Array.make 2#usize [ i8, 0#usize ])
  let i10 ← sends * i9
  let i11 ← profile.Profile.rows p
  let i12 ← 4#usize * i11
  let i13 ← hand.bytes (Array.make 2#usize [ i12, 0#usize ])
  let b6 ← Array.index_usize (Array.make 3#usize [ b1, b2, b3 ]) 2#usize
  let i14 ← lift (UScalar.cast_fromBool .Usize b6)
  let i15 ← i14 * 64#usize
  let i16 ← profile.Profile.keepers p
  let i17 ← i15 * i16
  let a1 ← profile.Profile.wires p
  let i18 ← hand.bytes a1
  let i19 ← sends * i18
  let a2 ← profile.Profile.products p
  let i20 ← hand.bytes a2
  ok (Array.make 7#usize [ i5, i7, i10, i13, i17, i19, i20 ])

/-- [outside_tables::hand::add_bundle]:
    Source: 'outside-tables/src/hand.rs' -/
def _root_.outside_tables.hand.add_bundle
  (before : core.result.Result Std.Usize seed_engine.Abort)
  (p : profile.Profile) (t : (Std.Usize × Std.Usize × Std.Usize))
  (b : Slice Std.U8) (kits : Slice (Array forms.Both 2#usize)) :
  Result ((core.result.Result Std.Usize seed_engine.Abort) × (Slice (Array
    forms.Both 2#usize)))
  := do
  let (turn, bundle, a) := t
  let cf ← core.result.Result.Insts.CoreOpsTry.branch before
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let each ← hand.sizes p turn bundle a
    let i ← Array.index_usize each 5#usize
    let products ← val + i
    let i1 ← Array.index_usize each 5#usize
    let i2 ← val + i1
    let i3 ← Array.index_usize each 6#usize
    let «end» ← i2 + i3
    let v ← profile.Profile.senders p turn bundle
    let s := alloc.vec.Vec.deref v
    let s1 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) b { start := val, «end» := products }
    let a1 ← profile.Profile.wires p
    let (r, kits1) ← hand.add_kits p (s, a) s1 (0#usize, a1) kits
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let v1 ← profile.Profile.arc p 0#usize p.m
      let s2 := alloc.vec.Vec.deref v1
      let s3 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) b
          { start := products, «end» }
      let a2 ← profile.Profile.products p
      let (r1, kits2) ← hand.add_kits p (s2, a) s3 (1#usize, a2) kits1
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        ok (core.result.Result.Ok «end», kits2)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            Std.Usize (core.convert.FromSame seed_engine.Abort) residual
        ok (r2, kits2)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Std.Usize (core.convert.FromSame seed_engine.Abort) residual
      ok (r1, kits1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Std.Usize (core.convert.FromSame seed_engine.Abort) residual
    ok (r, kits)

/-- [outside_tables::hand::spread]: loop body 2:
    Source: 'outside-tables/src/hand.rs' -/
@[rust_loop_body]
def _root_.outside_tables.hand.spread_loop0_loop0_loop0.body
  (p : profile.Profile) (rows : Slice Std.U64) (width : Std.Usize)
  (s : Std.Usize) (weight : Std.U64) (t : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    let i ← profile.Profile.slots p
    let i1 ← i * t
    let i2 ← i1 + s
    let i3 ← width * i2
    let i4 ← i3 + c
    let («to», index_mut_back) ← Slice.index_mut_usize out i4
    let i5 ← width * t
    let i6 ← i5 + c
    let i7 ← Slice.index_usize rows i6
    let i8 ← seed_engine.large.mul i7 weight
    let to1 ← seed_engine.large.add «to» i8
    let s1 := index_mut_back to1
    ok (cont (iter1, s1))

/-- [outside_tables::hand::spread]: loop 2:
    Source: 'outside-tables/src/hand.rs' -/
@[rust_loop]
def _root_.outside_tables.hand.spread_loop0_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (p : profile.Profile)
  (rows : Slice Std.U64) (width : Std.Usize) (out : Slice Std.U64)
  (s : Std.Usize) (weight : Std.U64) (t : Std.Usize) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, out1) => hand.spread_loop0_loop0_loop0.body p rows width s
      weight t iter1 out1)
    (iter, out)

/-- [outside_tables::hand::spread]: loop body 1:
    Source: 'outside-tables/src/hand.rs' -/
@[rust_loop_body]
def _root_.outside_tables.hand.spread_loop0_loop0.body
  (p : profile.Profile) (rows : Slice Std.U64) (width : Std.Usize)
  (s : Std.Usize) (weight : Std.U64) (iter : core.ops.range.Range Std.Usize)
  (out : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some t =>
    let out1 ←
      hand.spread_loop0_loop0_loop0 { start := 0#usize, «end» := width } p rows
        width out s weight t
    ok (cont (iter1, out1))

/-- [outside_tables::hand::spread]: loop 1:
    Source: 'outside-tables/src/hand.rs' -/
@[rust_loop]
def _root_.outside_tables.hand.spread_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (p : profile.Profile)
  (rows : Slice Std.U64) (width : Std.Usize) (out : Slice Std.U64)
  (s : Std.Usize) (weight : Std.U64) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, out1) => hand.spread_loop0_loop0.body p rows width s weight
      iter1 out1)
    (iter, out)

/-- [outside_tables::hand::spread]: loop body 0:
    Source: 'outside-tables/src/hand.rs' -/
@[rust_loop_body]
def _root_.outside_tables.hand.spread_loop0.body
  (p : profile.Profile) (senders : Slice Std.Usize) (a : Std.Usize)
  (rows : Slice Std.U64) (width : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some s =>
    let i ← profile.set senders
    let (weight, _) ← streams.weight p i a s
    let i1 ← profile.Profile.slots p
    let i2 ← 256#usize + i1
    let i3 ← i2 - 1#usize
    let i4 ← i3 - s
    let i5 ← profile.Profile.slots p
    let i6 ← i4 / i5
    let out1 ←
      hand.spread_loop0_loop0 { start := 0#usize, «end» := i6 } p rows width
        out s weight
    ok (cont (iter1, out1))

/-- [outside_tables::hand::spread]: loop 0:
    Source: 'outside-tables/src/hand.rs' -/
@[rust_loop]
def _root_.outside_tables.hand.spread_loop0
  (iter : core.ops.range.Range Std.Usize) (p : profile.Profile)
  (senders : Slice Std.Usize) (a : Std.Usize) (rows : Slice Std.U64)
  (width : Std.Usize) (out : Slice Std.U64) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, out1) => hand.spread_loop0.body p senders a rows width iter1
      out1)
    (iter, out)

/-- [outside_tables::hand::spread]:
    Source: 'outside-tables/src/hand.rs' -/
def _root_.outside_tables.hand.spread
  (p : profile.Profile) (senders : Slice Std.Usize) (a : Std.Usize)
  (rows : Slice Std.U64) (width : Std.Usize) (out : Slice Std.U64) :
  Result (Slice Std.U64)
  := do
  let i ← profile.Profile.slots p
  hand.spread_loop0 { start := 0#usize, «end» := i } p senders a rows width out

/-- [outside_tables::hand::add_rows]:
    Source: 'outside-tables/src/hand.rs' -/
def _root_.outside_tables.hand.add_rows
  (p : profile.Profile) (p1 : ((Slice Std.Usize) × Std.Usize))
  (b : Slice Std.U8) (width : Std.Usize) («to» : Slice Std.U64) :
  Result ((core.result.Result Unit seed_engine.Abort) × (Slice Std.U64))
  := do
  let (senders, a) := p1
  let b1 ← core.slice.Slice.is_empty b
  if b1
  then ok (core.result.Result.Ok (), «to»)
  else
    let i ← profile.Profile.rows p
    let i1 ← width * i
    let r ← seed_engine.large.take b i1
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let s := alloc.vec.Vec.deref val
      let to1 ← hand.spread p senders a s width «to»
      ok (core.result.Result.Ok (), to1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame seed_engine.Abort) residual
      ok (r1, «to»)

/-- [outside_tables::hand::add_wraps]:
    Source: 'outside-tables/src/hand.rs' -/
def _root_.outside_tables.hand.add_wraps
  (b : Slice Std.U8) (count : Std.Usize) («to» : forms.Both) :
  Result ((core.result.Result Unit seed_engine.Abort) × forms.Both)
  := do
  let b1 ← core.slice.Slice.is_empty b
  if b1
  then ok (core.result.Result.Ok (), «to»)
  else
    let r ← hand.take b (Array.make 2#usize [ 0#usize, count ])
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let to1 ← forms.Both.add «to» val (1#u64, seed_engine.k.K.ONE)
      ok (core.result.Result.Ok (), to1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame seed_engine.Abort) residual
      ok (r1, «to»)

/-- [outside_tables::hand::add_long]:
    Source: 'outside-tables/src/hand.rs' -/
def _root_.outside_tables.hand.add_long
  (b : Slice Std.U8) («to» : Slice Std.U32) :
  Result ((core.result.Result Unit seed_engine.Abort) × (Slice Std.U32))
  := do
  let b1 ← core.slice.Slice.is_empty b
  if b1
  then ok (core.result.Result.Ok (), «to»)
  else
    let i ← Array.index_usize frazil.profile.PLACES 0#usize
    let r ← seed_engine.wire.take_residues b i
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let s := alloc.vec.Vec.deref val
      let to1 ← hand.scaled s 1#u32 «to»
      ok (core.result.Result.Ok (), to1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame seed_engine.Abort) residual
      ok (r1, «to»)

/-- [outside_tables::hand::add_digits]:
    Source: 'outside-tables/src/hand.rs' -/
def _root_.outside_tables.hand.add_digits
  (b : Slice Std.U8) (bits : Std.Usize) («to» : Slice Std.U32) :
  Result ((core.result.Result Unit seed_engine.Abort) × (Slice Std.U32))
  := do
  let b1 ← core.slice.Slice.is_empty b
  if b1
  then ok (core.result.Result.Ok (), «to»)
  else
    let i ← Array.index_usize frazil.profile.PLACES 1#usize
    let r ← seed_engine.wire.take_values b i bits
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let s := alloc.vec.Vec.deref val
      let to1 ← hand.scaled s 1#u32 «to»
      ok (core.result.Result.Ok (), to1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame seed_engine.Abort) residual
      ok (r1, «to»)

/-- [outside_tables::hand::add_attempt]:
    Source: 'outside-tables/src/hand.rs' -/
def _root_.outside_tables.hand.add_attempt
  (before : core.result.Result Std.Usize seed_engine.Abort)
  (p : profile.Profile) (t : (Std.Usize × Std.Usize × Std.Usize))
  (b : Slice Std.U8) (kept : hand.Kept) (digits : Slice Std.U32) :
  Result ((core.result.Result Std.Usize seed_engine.Abort) × hand.Kept × (Slice
    Std.U32))
  := do
  let (turn, y, a) := t
  let cf ← core.result.Result.Insts.CoreOpsTry.branch before
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let each ← hand.sizes p turn y a
    let i ← Array.index_usize each 0#usize
    let wide ← val + i
    let i1 ← Array.index_usize each 0#usize
    let i2 ← val + i1
    let i3 ← Array.index_usize each 1#usize
    let wires ← i2 + i3
    let i4 ← Array.index_usize each 2#usize
    let products ← wires + i4
    let i5 ← Array.index_usize each 2#usize
    let i6 ← wires + i5
    let i7 ← Array.index_usize each 3#usize
    let wraps ← i6 + i7
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) b { start := val, «end» := wide }
    let (r, digits1) ← hand.add_digits s p.digits digits
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let s1 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) b
          { start := wide, «end» := wires }
      let (s2, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut kept.y)
      let (r1, s3) ← hand.add_long s1 s2
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let v ← profile.Profile.senders p turn y
        let s4 := alloc.vec.Vec.deref v
        let s5 ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) b
            { start := wires, «end» := products }
        let (v1, index_mut_back) ← Array.index_mut_usize kept.u 0#usize
        let (s6, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v1)
        let (r2, s7) ← hand.add_rows p (s4, a) s5 1#usize s6
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r2
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          let v2 ← profile.Profile.arc p 0#usize p.m
          let s8 := alloc.vec.Vec.deref v2
          let s9 ←
            core.slice.index.Slice.index
              (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) b
              { start := products, «end» := wraps }
          let v3 := deref_mut_back1 s7
          let a1 := index_mut_back v3
          let (v4, index_mut_back1) ← Array.index_mut_usize a1 1#usize
          let (s10, deref_mut_back2) ← lift (alloc.vec.Vec.deref_mut v4)
          let (r3, s11) ← hand.add_rows p (s8, a) s9 4#usize s10
          let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r3
          match cf4 with
          | core.ops.control_flow.ControlFlow.Continue _ =>
            let i8 ← Array.index_usize each 4#usize
            let i9 ← wraps + i8
            let s12 ←
              core.slice.index.Slice.index
                (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) b
                { start := wraps, «end» := i9 }
            let i10 ← profile.Profile.keepers p
            let i11 ← 2#usize * i10
            let (r4, b1) ← hand.add_wraps s12 i11 kept.wraps
            let cf5 ← core.result.Result.Insts.CoreOpsTry.branch r4
            match cf5 with
            | core.ops.control_flow.ControlFlow.Continue _ =>
              let i12 ← Array.index_usize each 4#usize
              let i13 ← wraps + i12
              let v5 := deref_mut_back s3
              let v6 := deref_mut_back2 s11
              let a2 := index_mut_back1 v6
              ok (core.result.Result.Ok i13,
                { kept with y := v5, u := a2, wraps := b1 }, digits1)
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r5 ←
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  Std.Usize (core.convert.FromSame seed_engine.Abort) residual
              let v5 := deref_mut_back s3
              let v6 := deref_mut_back2 s11
              let a2 := index_mut_back1 v6
              ok (r5, { kept with y := v5, u := a2, wraps := b1 }, digits1)
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r4 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                Std.Usize (core.convert.FromSame seed_engine.Abort) residual
            let v5 := deref_mut_back s3
            let v6 := deref_mut_back2 s11
            let a2 := index_mut_back1 v6
            ok (r4, { kept with y := v5, u := a2 }, digits1)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r3 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              Std.Usize (core.convert.FromSame seed_engine.Abort) residual
          let v2 := deref_mut_back s3
          let v3 := deref_mut_back1 s7
          let a1 := index_mut_back v3
          ok (r3, { kept with y := v2, u := a1 }, digits1)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            Std.Usize (core.convert.FromSame seed_engine.Abort) residual
        let v := deref_mut_back s3
        ok (r2, { kept with y := v }, digits1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Std.Usize (core.convert.FromSame seed_engine.Abort) residual
      ok (r1, kept, digits1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Std.Usize (core.convert.FromSame seed_engine.Abort) residual
    ok (r, kept, digits)

/-- [outside_tables::hand::sent_bytes]: loop body 0:
    Source: 'outside-tables/src/hand.rs' -/
@[rust_loop_body]
def _root_.outside_tables.hand.sent_bytes_loop0.body
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (p : frazil.profile.Profile) (a : Array Std.Usize 2#usize) (i4 : Std.Usize)
  (i5 : Std.Usize) (a1 : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (sum : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some y =>
    let each ←
      hand.sizes
        {
          m := i,
          h := i1,
          n := i2,
          t := i3,
          inner := p,
          makers := a,
          digits := i4
        } i5 y a1
    let i6 ← Array.index_usize each 0#usize
    let i7 ← Array.index_usize each 1#usize
    let i8 ← i6 + i7
    let i9 ← Array.index_usize each 2#usize
    let i10 ← i8 + i9
    let i11 ← Array.index_usize each 3#usize
    let i12 ← i10 + i11
    let i13 ← Array.index_usize each 4#usize
    let i14 ← i12 + i13
    let i15 ← Array.index_usize each 4#usize
    let i16 ←
      profile.Profile.keepers
        {
          m := i,
          h := i1,
          n := i2,
          t := i3,
          inner := p,
          makers := a,
          digits := i4
        }
    let i17 ← i15 / i16
    let i18 ← i14 + i17
    let sum1 ← sum + i18
    ok (cont (iter1, sum1))

/-- [outside_tables::hand::sent_bytes]: loop 0:
    Source: 'outside-tables/src/hand.rs' -/
@[rust_loop]
def _root_.outside_tables.hand.sent_bytes_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (p : frazil.profile.Profile)
  (a : Array Std.Usize 2#usize) (i4 : Std.Usize) (i5 : Std.Usize)
  (a1 : Std.Usize) (sum : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, sum1) => hand.sent_bytes_loop0.body i i1 i2 i3 p a i4 i5 a1
      iter1 sum1)
    (iter, sum)

/-- [outside_tables::hand::sent_bytes]: loop body 1:
    Source: 'outside-tables/src/hand.rs' -/
@[rust_loop_body]
def _root_.outside_tables.hand.sent_bytes_loop1.body
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (p : frazil.profile.Profile) (a : Array Std.Usize 2#usize) (i4 : Std.Usize)
  (i5 : Std.Usize) (a1 : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (sum : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some b =>
    let a2 ←
      hand.sizes
        {
          m := i,
          h := i1,
          n := i2,
          t := i3,
          inner := p,
          makers := a,
          digits := i4
        } i5 b a1
    let i6 ← Array.index_usize a2 5#usize
    let a3 ←
      profile.Profile.products
        {
          m := i,
          h := i1,
          n := i2,
          t := i3,
          inner := p,
          makers := a,
          digits := i4
        }
    let i7 ← hand.bytes a3
    let i8 ← i6 + i7
    let sum1 ← sum + i8
    ok (cont (iter1, sum1))

/-- [outside_tables::hand::sent_bytes]: loop 1:
    Source: 'outside-tables/src/hand.rs' -/
@[rust_loop]
def _root_.outside_tables.hand.sent_bytes_loop1
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (p : frazil.profile.Profile)
  (a : Array Std.Usize 2#usize) (i4 : Std.Usize) (i5 : Std.Usize)
  (a1 : Std.Usize) (sum : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, sum1) => hand.sent_bytes_loop1.body i i1 i2 i3 p a i4 i5 a1
      iter1 sum1)
    (iter, sum)

/-- [outside_tables::hand::sent_bytes]: loop body 2:
    Source: 'outside-tables/src/hand.rs' -/
@[rust_loop_body]
def _root_.outside_tables.hand.sent_bytes_loop2.body
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (p : frazil.profile.Profile) (a : Array Std.Usize 2#usize) (i4 : Std.Usize)
  (i5 : Std.Usize) (a1 : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (sum : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some i6 =>
    let v ←
      profile.Profile.keepers_of
        {
          m := i,
          h := i1,
          n := i2,
          t := i3,
          inner := p,
          makers := a,
          digits := i4
        } i5 i6
    let s := alloc.vec.Vec.deref v
    let b ← core.slice.Slice.contains core.cmp.PartialEqUsize s a1
    let i7 ← lift (UScalar.cast_fromBool .Usize b)
    let i8 ← 64#usize * i7
    let sum1 ← sum + i8
    ok (cont (iter1, sum1))

/-- [outside_tables::hand::sent_bytes]: loop 2:
    Source: 'outside-tables/src/hand.rs' -/
@[rust_loop]
def _root_.outside_tables.hand.sent_bytes_loop2
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (p : frazil.profile.Profile)
  (a : Array Std.Usize 2#usize) (i4 : Std.Usize) (i5 : Std.Usize)
  (a1 : Std.Usize) (sum : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, sum1) => hand.sent_bytes_loop2.body i i1 i2 i3 p a i4 i5 a1
      iter1 sum1)
    (iter, sum)

/-- [outside_tables::hand::sent_bytes]:
    Source: 'outside-tables/src/hand.rs' -/
def _root_.outside_tables.hand.sent_bytes
  (p : profile.Profile) (order1 : order.Order) (a : Std.Usize) :
  Result Std.Usize
  := do
  let sum ← 32#usize * p.t
  let i ← Array.index_usize order1.counts 0#usize
  let sum1 ←
    hand.sent_bytes_loop0 { start := 0#usize, «end» := i } p.m p.h p.n 
      p.t p.inner p.makers p.digits order1.turn a sum
  let i1 ← Array.index_usize order1.counts 1#usize
  let i2 ← profile.Profile.slots p
  let i3 ← i1 / i2
  let sum2 ←
    hand.sent_bytes_loop1 { start := 0#usize, «end» := i3 } p.m p.h p.n 
      p.t p.inner p.makers p.digits order1.turn a sum1
  let i4 ← Array.index_usize order1.counts 2#usize
  hand.sent_bytes_loop2 { start := 0#usize, «end» := i4 } p.m p.h p.n 
    p.t p.inner p.makers p.digits order1.turn a sum2

/-- [outside_tables::hand::add_helper]: loop body 0:
    Source: 'outside-tables/src/hand.rs' -/
@[rust_loop_body]
def _root_.outside_tables.hand.add_helper_loop0.body
  (a : Std.Usize) (b : Slice Std.U8) (p : profile.Profile)
  (order1 : order.Order) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec hand.Kept) (digits : Slice (alloc.vec.Vec Std.U32))
  (next : core.result.Result Std.Usize seed_engine.Abort) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    hand.Kept) × (Slice (alloc.vec.Vec Std.U32)) × (core.result.Result
    Std.Usize seed_engine.Abort)) ((alloc.vec.Vec hand.Kept) × (Slice
    (alloc.vec.Vec Std.U32)) × order.Order × (core.result.Result Std.Usize
    seed_engine.Abort)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v, digits, order1, next))
  | some y =>
    let (k, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice hand.Kept)
        v y
    let (v1, index_mut_back1) ← Slice.index_mut_usize digits y
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut v1)
    let (next1, k1, s1) ← hand.add_attempt next p (order1.turn, y, a) b k s
    let v2 := deref_mut_back s1
    let v3 := index_mut_back k1
    let s2 := index_mut_back1 v2
    ok (cont (iter1, v3, s2, next1))

/-- [outside_tables::hand::add_helper]: loop 0:
    Source: 'outside-tables/src/hand.rs' -/
@[rust_loop]
def _root_.outside_tables.hand.add_helper_loop0
  (iter : core.ops.range.Range Std.Usize) (a : Std.Usize) (b : Slice Std.U8)
  (v : alloc.vec.Vec hand.Kept) (digits : Slice (alloc.vec.Vec Std.U32))
  (p : profile.Profile) (order1 : order.Order)
  (next : core.result.Result Std.Usize seed_engine.Abort) :
  Result ((alloc.vec.Vec hand.Kept) × (Slice (alloc.vec.Vec Std.U32)) ×
    order.Order × (core.result.Result Std.Usize seed_engine.Abort))
  := do
  loop
    (fun (iter1, v1, digits1, next1) => hand.add_helper_loop0.body a b p order1
      iter1 v1 digits1 next1)
    (iter, v, digits, next)

/-- [outside_tables::hand::add_helper]: loop body 1:
    Source: 'outside-tables/src/hand.rs' -/
@[rust_loop_body]
def _root_.outside_tables.hand.add_helper_loop1.body
  (a : Std.Usize) (b : Slice Std.U8) (p : profile.Profile)
  (order1 : order.Order) (slots : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array forms.Both 2#usize))
  (next : core.result.Result Std.Usize seed_engine.Abort) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    forms.Both 2#usize)) × (core.result.Result Std.Usize seed_engine.Abort))
    ((alloc.vec.Vec (Array forms.Both 2#usize)) × order.Order ×
    (core.result.Result Std.Usize seed_engine.Abort)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v, order1, next))
  | some i =>
    let i1 ← slots * i
    let i2 ← i + 1#usize
    let i3 ← slots * i2
    let (s, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
        (Array forms.Both 2#usize)) v { start := i1, «end» := i3 }
    let (next1, s1) ← hand.add_bundle next p (order1.turn, i, a) b s
    let v1 := index_mut_back s1
    ok (cont (iter1, v1, next1))

/-- [outside_tables::hand::add_helper]: loop 1:
    Source: 'outside-tables/src/hand.rs' -/
@[rust_loop]
def _root_.outside_tables.hand.add_helper_loop1
  (iter : core.ops.range.Range Std.Usize) (a : Std.Usize) (b : Slice Std.U8)
  (v : alloc.vec.Vec (Array forms.Both 2#usize)) (p : profile.Profile)
  (order1 : order.Order) (slots : Std.Usize)
  (next : core.result.Result Std.Usize seed_engine.Abort) :
  Result ((alloc.vec.Vec (Array forms.Both 2#usize)) × order.Order ×
    (core.result.Result Std.Usize seed_engine.Abort))
  := do
  loop
    (fun (iter1, v1, next1) => hand.add_helper_loop1.body a b p order1 slots
      iter1 v1 next1)
    (iter, v, next)

/-- [outside_tables::hand::add_helper]: loop body 2:
    Source: 'outside-tables/src/hand.rs' -/
@[rust_loop_body]
def _root_.outside_tables.hand.add_helper_loop2.body
  (a : Std.Usize) (b : Slice Std.U8) (p : profile.Profile)
  (order1 : order.Order) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec hand.Kept) («at» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    hand.Kept) × Std.Usize) ((alloc.vec.Vec hand.Kept) × order.Order ×
    Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v, order1, «at»))
  | some y =>
    let (k, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice hand.Kept)
        v y
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut k.shown)
    let (at1, s1) ← hand.add_shown p (order1.turn, y, a) b «at» s
    let v1 := deref_mut_back s1
    let v2 := index_mut_back { k with shown := v1 }
    ok (cont (iter1, v2, at1))

/-- [outside_tables::hand::add_helper]: loop 2:
    Source: 'outside-tables/src/hand.rs' -/
@[rust_loop]
def _root_.outside_tables.hand.add_helper_loop2
  (iter : core.ops.range.Range Std.Usize) (a : Std.Usize) (b : Slice Std.U8)
  (v : alloc.vec.Vec hand.Kept) (p : profile.Profile) (order1 : order.Order)
  («at» : Std.Usize) :
  Result ((alloc.vec.Vec hand.Kept) × order.Order × Std.Usize)
  := do
  loop
    (fun (iter1, v1, at1) => hand.add_helper_loop2.body a b p order1 iter1 v1
      at1)
    (iter, v, «at»)

/-- [outside_tables::hand::add_helper]: loop body 3:
    Source: 'outside-tables/src/hand.rs' -/
@[rust_loop_body]
def _root_.outside_tables.hand.add_helper_loop3.body
  (a : Std.Usize) (b : Slice Std.U8) (p : profile.Profile)
  (order1 : order.Order) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U8)) («at» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8)) × Std.Usize) ((alloc.vec.Vec (alloc.vec.Vec
    Std.U8)) × Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v, «at»))
  | some i =>
    let (v1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec Std.U8)) v i
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut v1)
    let (at1, s1) ← hand.add_shown p (order1.turn, i, a) b «at» s
    let v2 := deref_mut_back s1
    let v3 := index_mut_back v2
    ok (cont (iter1, v3, at1))

/-- [outside_tables::hand::add_helper]: loop 3:
    Source: 'outside-tables/src/hand.rs' -/
@[rust_loop]
def _root_.outside_tables.hand.add_helper_loop3
  (iter : core.ops.range.Range Std.Usize) (a : Std.Usize) (b : Slice Std.U8)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (p : profile.Profile)
  (order1 : order.Order) («at» : Std.Usize) :
  Result ((alloc.vec.Vec (alloc.vec.Vec Std.U8)) × Std.Usize)
  := do
  loop
    (fun (iter1, v1, at1) => hand.add_helper_loop3.body a b p order1 iter1 v1
      at1)
    (iter, v, «at»)

/-- [outside_tables::hand::add_helper]:
    Source: 'outside-tables/src/hand.rs' -/
def _root_.outside_tables.hand.add_helper
  (before : core.result.Result Unit seed_engine.Abort)
  (p : (profile.Profile × order.Order)) (a : Std.Usize) (b : Slice Std.U8)
  (out : hand.Handed) (digits : Slice (alloc.vec.Vec Std.U32)) :
  Result ((core.result.Result Unit seed_engine.Abort) × hand.Handed × (Slice
    (alloc.vec.Vec Std.U32)))
  := do
  let (p1, order1) := p
  let cf ← core.result.Result.Insts.CoreOpsTry.branch before
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let i := Slice.len b
    let i1 ← hand.sent_bytes p1 order1 a
    if i != i1
    then ok (core.result.Result.Err seed_engine.Abort.Malformed, out, digits)
    else
      let slots ← profile.Profile.slots p1
      let i2 := alloc.vec.Vec.len out.attempts
      let (v, digits1, order2, next) ←
        hand.add_helper_loop0 { start := 0#usize, «end» := i2 } a b
          out.attempts digits p1 order1 (core.result.Result.Ok 0#usize)
      let i3 := alloc.vec.Vec.len out.kits
      let i4 ← i3 / slots
      let (v1, order3, next1) ←
        hand.add_helper_loop1 { start := 0#usize, «end» := i4 } a b out.kits p1
          order2 slots next
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch next1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let i5 := alloc.vec.Vec.len v
        let (v2, order4, «at») ←
          hand.add_helper_loop2 { start := 0#usize, «end» := i5 } a b v p1
            order3 val
        let i6 := alloc.vec.Vec.len out.coins
        let (v3, at1) ←
          hand.add_helper_loop3 { start := 0#usize, «end» := i6 } a b 
            out.coins p1 order4 «at»
        let s ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) b
            { start := at1 }
        let v4 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
        let v5 ← alloc.vec.Vec.push out.macs v4
        ok (core.result.Result.Ok (),
          { attempts := v2, kits := v1, coins := v3, macs := v5 }, digits1)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            Unit (core.convert.FromSame seed_engine.Abort) residual
        ok (r, { out with attempts := v, kits := v1 }, digits1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame seed_engine.Abort) residual
    ok (r, out, digits)

/-- [outside_tables::hand::add]: loop body 0:
    Source: 'outside-tables/src/hand.rs' -/
@[rust_loop_body]
def _root_.outside_tables.hand.add_loop0.body
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (p : frazil.profile.Profile) (a : Array Std.Usize 2#usize) (i4 : Std.Usize)
  (a1 : Array Std.Usize 3#usize) (b : Bool) (i5 : Std.Usize) (i6 : Std.U64)
  (messages : Slice (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize) (out : hand.Handed)
  (digits : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (result : core.result.Result Unit seed_engine.Abort) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × hand.Handed ×
    (alloc.vec.Vec (alloc.vec.Vec Std.U32)) × (core.result.Result Unit
    seed_engine.Abort)) (hand.Handed × (alloc.vec.Vec (alloc.vec.Vec Std.U32))
    × (core.result.Result Unit seed_engine.Abort)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, digits, result))
  | some a2 =>
    let v ← Slice.index_usize messages a2
    let s := alloc.vec.Vec.deref v
    let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut digits)
    let (result1, out1, s2) ←
      hand.add_helper result
        ({
           m := i,
           h := i1,
           n := i2,
           t := i3,
           inner := p,
           makers := a,
           digits := i4
         }, { counts := a1, short := b, turn := i5, signers := i6 }) a2 s out
        s1
    let digits1 := deref_mut_back s2
    ok (cont (iter1, out1, digits1, result1))

/-- [outside_tables::hand::add]: loop 0:
    Source: 'outside-tables/src/hand.rs' -/
@[rust_loop]
def _root_.outside_tables.hand.add_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (p : frazil.profile.Profile)
  (a : Array Std.Usize 2#usize) (i4 : Std.Usize) (a1 : Array Std.Usize 3#usize)
  (b : Bool) (i5 : Std.Usize) (i6 : Std.U64)
  (messages : Slice (alloc.vec.Vec Std.U8)) (out : hand.Handed)
  (digits : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (result : core.result.Result Unit seed_engine.Abort) :
  Result (hand.Handed × (alloc.vec.Vec (alloc.vec.Vec Std.U32)) ×
    (core.result.Result Unit seed_engine.Abort))
  := do
  loop
    (fun (iter1, out1, digits1, result1) => hand.add_loop0.body i i1 i2 i3 p a
      i4 a1 b i5 i6 messages iter1 out1 digits1 result1)
    (iter, out, digits, result)

/-- [outside_tables::hand::add]: loop body 1:
    Source: 'outside-tables/src/hand.rs' -/
@[rust_loop_body]
def _root_.outside_tables.hand.add_loop1.body
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (p : frazil.profile.Profile) (a : Array Std.Usize 2#usize) (i4 : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec hand.Kept)
  (digits : alloc.vec.Vec (alloc.vec.Vec Std.U32)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    hand.Kept) × (alloc.vec.Vec (alloc.vec.Vec Std.U32))) (alloc.vec.Vec
    hand.Kept))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some y =>
    let (v1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec Std.U32)) digits y
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut v1)
    let (v2, s1) ←
      hand.commitment
        {
          m := i,
          h := i1,
          n := i2,
          t := i3,
          inner := p,
          makers := a,
          digits := i4
        } s
    let (k, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice hand.Kept)
        v y
    let v3 := index_mut_back1 { k with w := v2 }
    let v4 := deref_mut_back s1
    let digits1 := index_mut_back v4
    ok (cont (iter1, v3, digits1))

/-- [outside_tables::hand::add]: loop 1:
    Source: 'outside-tables/src/hand.rs' -/
@[rust_loop]
def _root_.outside_tables.hand.add_loop1
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (p : frazil.profile.Profile)
  (a : Array Std.Usize 2#usize) (i4 : Std.Usize) (v : alloc.vec.Vec hand.Kept)
  (digits : alloc.vec.Vec (alloc.vec.Vec Std.U32)) :
  Result (alloc.vec.Vec hand.Kept)
  := do
  loop
    (fun (iter1, v1, digits1) => hand.add_loop1.body i i1 i2 i3 p a i4 iter1 v1
      digits1)
    (iter, v, digits)

/-- [outside_tables::hand::add]:
    Source: 'outside-tables/src/hand.rs' -/
def _root_.outside_tables.hand.add
  (p : profile.Profile) (order1 : order.Order)
  (messages : Slice (alloc.vec.Vec Std.U8)) :
  Result (core.result.Result hand.Handed seed_engine.Abort)
  := do
  let i := Slice.len messages
  if i != p.m
  then ok (core.result.Result.Err seed_engine.Abort.Order)
  else
    let out ← hand.blank p order1
    let i1 ← Array.index_usize frazil.profile.PLACES 1#usize
    let v ← alloc.vec.from_elem core.clone.CloneU32 0#u32 i1
    let i2 ← Array.index_usize order1.counts 0#usize
    let digits ←
      alloc.vec.from_elem (core.clone.CloneallocvecVec core.clone.CloneU32) v
        i2
    let (out1, digits1, result) ←
      hand.add_loop0 { start := 0#usize, «end» := p.m } p.m p.h p.n p.t 
        p.inner p.makers p.digits order1.counts order1.short order1.turn
        order1.signers messages out digits (core.result.Result.Ok ())
    let cf ← core.result.Result.Insts.CoreOpsTry.branch result
    match cf with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let i3 := alloc.vec.Vec.len out1.attempts
      let v1 ←
        hand.add_loop1 { start := 0#usize, «end» := i3 } p.m p.h p.n 
          p.t p.inner p.makers p.digits out1.attempts digits1
      let s := alloc.vec.Vec.deref out1.macs
      let r ← key.sums s p.m p.t
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val =>
        ok (core.result.Result.Ok { out1 with attempts := v1, macs := val })
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          hand.Handed (core.convert.FromSame seed_engine.Abort) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        hand.Handed (core.convert.FromSame seed_engine.Abort) residual

/-- [outside_tables::hand::mix]:
    Source: 'outside-tables/src/hand.rs' -/
def _root_.outside_tables.hand.mix
  (key1 : Array Std.U8 32#usize) (label : streams.Label)
  (vectors : Array Std.U8 2#usize) (p : (Std.Usize × Std.Usize))
  (x : forms.Both) (add : Bool) :
  Result forms.Both
  := do
  let (a, j) := p
  let i ← Array.index_usize vectors 0#usize
  let s ← streams.stream key1 label i a j
  let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut x.p)
  let (_, s2) ← streams.mix_p s s1 add
  let b ← alloc.vec.Vec.is_empty Global x.k
  if b
  then let v := deref_mut_back s2
       ok { x with p := v }
  else
    let i1 ← Array.index_usize vectors 1#usize
    let s3 ← streams.stream key1 label i1 a j
    let (s4, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut x.k)
    let (_, s5) ← streams.mix_k s3 s4
    let v := deref_mut_back s2
    let v1 := deref_mut_back1 s5
    ok { p := v, k := v1 }

/-- [outside_tables::hand::shares]: loop body 0:
    Source: 'outside-tables/src/hand.rs' -/
@[rust_loop_body]
def _root_.outside_tables.hand.shares_loop.body
  (p : profile.Profile) (me : Std.Usize) (vectors : Array Std.U8 2#usize)
  (senders : Slice Std.Usize) (slot : Std.Usize)
  (lens : Array Std.Usize 2#usize) (layer : Slice (Array Std.U8 32#usize))
  (label : streams.Label) (iter : core.ops.range.Range Std.Usize)
  (out : forms.Both) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × forms.Both)
    forms.Both)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let x ← forms.Both.zeros lens
    let i1 ← Slice.index_usize senders i
    let a ← Slice.index_usize layer i1
    let i2 ← Slice.index_usize senders i
    let x1 ← hand.mix a label vectors (i2, me) x true
    let i3 ← profile.set senders
    let i4 ← Slice.index_usize senders i
    let p1 ← streams.weight p i3 i4 slot
    let out1 ← forms.Both.add out x1 p1
    ok (cont (iter1, out1))

/-- [outside_tables::hand::shares]: loop 0:
    Source: 'outside-tables/src/hand.rs' -/
@[rust_loop]
def _root_.outside_tables.hand.shares_loop
  (iter : core.ops.range.Range Std.Usize) (p : profile.Profile)
  (me : Std.Usize) (vectors : Array Std.U8 2#usize) (senders : Slice Std.Usize)
  (slot : Std.Usize) (lens : Array Std.Usize 2#usize)
  (layer : Slice (Array Std.U8 32#usize)) (label : streams.Label)
  (out : forms.Both) :
  Result forms.Both
  := do
  loop
    (fun (iter1, out1) => hand.shares_loop.body p me vectors senders slot lens
      layer label iter1 out1)
    (iter, out)

/-- [outside_tables::hand::shares]:
    Source: 'outside-tables/src/hand.rs' -/
def _root_.outside_tables.hand.shares
  (p : profile.Profile) (p1 : ((Slice (Array Std.U8 32#usize)) × Std.Usize))
  (p2 : (streams.Label × (Array Std.U8 2#usize))) (senders : Slice Std.Usize)
  (slot : Std.Usize) (lens : Array Std.Usize 2#usize) :
  Result forms.Both
  := do
  let (layer, me) := p1
  let (label, vectors) := p2
  let out ← forms.Both.zeros lens
  let i := Slice.len senders
  hand.shares_loop { start := 0#usize, «end» := i } p me vectors senders slot
    lens layer label out

/-- [outside_tables::hand::round]: loop body 0:
    Source: 'outside-tables/src/hand.rs' -/
@[rust_loop_body]
def _root_.outside_tables.hand.round_loop.body
  (p : profile.Profile) (me : Std.Usize) («name» : view.Name)
  (senders : Slice Std.Usize) (width : Std.Usize)
  (layer : Slice (Array Std.U8 32#usize)) (vectors : Array Std.U8 2#usize)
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
    let i1 ← profile.Profile.rows p
    let i2 ← width * i1
    let x ← forms.Both.zeros (Array.make 2#usize [ i2, 0#usize ])
    let i3 ← Slice.index_usize senders i
    let a ← Slice.index_usize layer i3
    let i4 ← Slice.index_usize senders i
    let x1 ← hand.mix a (streams.Label.Hand «name») vectors (i4, me) x true
    let i5 ← Slice.index_usize senders i
    let s := alloc.vec.Vec.deref x1.p
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U64.Insts.ZeroizeDefaultIsZeroes)) out
    let (s1, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v)
    let s2 ← hand.spread p senders i5 s width s1
    let v1 := deref_mut_back1 s2
    let out1 := deref_mut_back v1
    ok (cont (iter1, out1))

/-- [outside_tables::hand::round]: loop 0:
    Source: 'outside-tables/src/hand.rs' -/
@[rust_loop]
def _root_.outside_tables.hand.round_loop
  (iter : core.ops.range.Range Std.Usize) (p : profile.Profile)
  (me : Std.Usize) («name» : view.Name) (senders : Slice Std.Usize)
  (width : Std.Usize) (layer : Slice (Array Std.U8 32#usize))
  (vectors : Array Std.U8 2#usize)
  (out : zeroize.Zeroizing (alloc.vec.Vec Std.U64)) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U64))
  := do
  loop
    (fun (iter1, out1) => hand.round_loop.body p me «name» senders width layer
      vectors iter1 out1)
    (iter, out)

/-- [outside_tables::hand::round]:
    Source: 'outside-tables/src/hand.rs' -/
def _root_.outside_tables.hand.round
  (p : profile.Profile) (p1 : ((Slice (Array Std.U8 32#usize)) × Std.Usize))
  («name» : view.Name) (senders : Slice Std.Usize) (width : Std.Usize) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U64))
  := do
  let (layer, me) := p1
  let vectors ←
    if width = 1#usize
    then ok streams.WIRES
    else ok streams.PRODUCTS
  let i ← 256#usize * width
  let v ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i
  let out ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes)) v
  let i1 := Slice.len senders
  hand.round_loop { start := 0#usize, «end» := i1 } p me «name» senders width
    layer vectors out

/-- [outside_tables::hand::keyed]: loop body 0:
    Source: 'outside-tables/src/hand.rs' -/
@[rust_loop_body]
def _root_.outside_tables.hand.keyed_loop.body
  (kid : Array Std.U8 64#usize) (me : Std.Usize) (signers : Std.U64)
  (layer : Slice (Array Std.U8 32#usize)) (first : Slice Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (x : zeroize.Zeroizing (alloc.vec.Vec Std.U32)) (v : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec Std.U32)) × (alloc.vec.Vec Std.U32)) (alloc.vec.Vec
    Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some i =>
    let i1 ← Slice.index_usize first i
    let a ← Slice.index_usize layer i1
    let i2 ← Slice.index_usize first i
    let s ←
      streams.stream a (streams.Label.Enrol kid signers) streams.LONG i2 me
    let (v1, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) x
    let (s1, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v1)
    let (_, s2) ← seed_engine.hash.residues s s1
    let v2 := deref_mut_back1 s2
    let x1 := deref_mut_back v2
    let v3 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) x1
    let s3 := alloc.vec.Vec.deref v3
    let i3 ← profile.set first
    let i4 ← Slice.index_usize first i
    let i5 ← seed_engine.fq.lagrange_at i3 i4 1#usize
    let (s4, deref_mut_back2) ← lift (alloc.vec.Vec.deref_mut v)
    let s5 ← hand.scaled s3 i5 s4
    let v4 := deref_mut_back2 s5
    ok (cont (iter1, x1, v4))

/-- [outside_tables::hand::keyed]: loop 0:
    Source: 'outside-tables/src/hand.rs' -/
@[rust_loop]
def _root_.outside_tables.hand.keyed_loop
  (kid : Array Std.U8 64#usize) (iter : core.ops.range.Range Std.Usize)
  (me : Std.Usize) (signers : Std.U64) (layer : Slice (Array Std.U8 32#usize))
  (first : Slice Std.Usize) (x : zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  (v : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, x1, v1) => hand.keyed_loop.body kid me signers layer first
      iter1 x1 v1)
    (iter, x, v)

/-- [outside_tables::hand::keyed]:
    Source: 'outside-tables/src/hand.rs' -/
def _root_.outside_tables.hand.keyed
  (p : profile.Profile) (p1 : ((Slice (Array Std.U8 32#usize)) × Std.Usize))
  (kid : Array Std.U8 64#usize) (signers : Std.U64) :
  Result forms.Enrolled
  := do
  let (layer, me) := p1
  let all ← profile.Profile.enrollers p signers
  let i ← profile.Profile.keepers p
  let first ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.Usize) all { «end» := i }
  let i1 ← Array.index_usize frazil.profile.PLACES 0#usize
  let v ← alloc.vec.from_elem core.clone.CloneU32 0#u32 i1
  let x ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) v
  let a ← forms.KEY_WIRES
  let wires ←
    hand.shares p p1 (streams.Label.Enrol kid signers, streams.WIRES) first
      0#usize a
  let s := alloc.vec.Vec.deref all
  let a1 ← forms.KEY_PRODUCTS
  let products ←
    hand.shares p p1 (streams.Label.Enrol kid signers, streams.PRODUCTS) s
      0#usize a1
  let i2 ← Array.index_usize frazil.profile.PLACES 0#usize
  let v1 ← alloc.vec.from_elem core.clone.CloneU32 0#u32 i2
  let i3 := Slice.len first
  let v2 ←
    hand.keyed_loop kid { start := 0#usize, «end» := i3 } me signers layer
      first x v1
  ok { s1 := v2, wires, products }

/-- [outside_tables::hand::row]: loop body 0:
    Source: 'outside-tables/src/hand.rs' -/
@[rust_loop_body]
def _root_.outside_tables.hand.row_loop.body
  (me : Std.Usize) (signers : Slice Std.Usize) (vectors : Array Std.U8 2#usize)
  (layer : Slice (Array Std.U8 32#usize)) (label : streams.Label)
  (iter : core.ops.range.Range Std.Usize) (x : forms.Both) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × forms.Both)
    forms.Both)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some i =>
    let i1 ← Slice.index_usize signers i
    let a ← Slice.index_usize layer i1
    let i2 ← Slice.index_usize signers i
    let x1 ← hand.mix a label vectors (me, i2) x false
    ok (cont (iter1, x1))

/-- [outside_tables::hand::row]: loop 0:
    Source: 'outside-tables/src/hand.rs' -/
@[rust_loop]
def _root_.outside_tables.hand.row_loop
  (iter : core.ops.range.Range Std.Usize) (me : Std.Usize)
  (signers : Slice Std.Usize) (vectors : Array Std.U8 2#usize) (x : forms.Both)
  (layer : Slice (Array Std.U8 32#usize)) (label : streams.Label) :
  Result forms.Both
  := do
  loop
    (fun (iter1, x1) => hand.row_loop.body me signers vectors layer label iter1
      x1)
    (iter, x)

/-- [outside_tables::hand::row]:
    Source: 'outside-tables/src/hand.rs' -/
def _root_.outside_tables.hand.row
  (p : ((Slice (Array Std.U8 32#usize)) × Std.Usize))
  (signers : Slice Std.Usize) (p1 : (streams.Label × (Array Std.U8 2#usize)))
  (x : forms.Both) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let (layer, me) := p
  let (label, vectors) := p1
  let i := Slice.len signers
  let x1 ←
    hand.row_loop { start := 0#usize, «end» := i } me signers vectors x layer
      label
  hand.put x1 out

/-- [outside_tables::hand::hide]: loop body 0:
    Source: 'outside-tables/src/hand.rs' -/
@[rust_loop_body]
def _root_.outside_tables.hand.hide_loop.body
  (me : Std.Usize) (signers : Slice Std.Usize) (label : streams.Label)
  (layer : Slice (Array Std.U8 32#usize))
  (iter : core.ops.range.Range Std.Usize) (x : Slice Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U32))
    (Slice Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some i =>
    let i1 ← Slice.index_usize signers i
    let a ← Slice.index_usize layer i1
    let i2 ← Slice.index_usize signers i
    let s ← streams.stream a label streams.LONG me i2
    let (_, x1) ← streams.mix_q s x false
    ok (cont (iter1, x1))

/-- [outside_tables::hand::hide]: loop 0:
    Source: 'outside-tables/src/hand.rs' -/
@[rust_loop]
def _root_.outside_tables.hand.hide_loop
  (iter : core.ops.range.Range Std.Usize) (me : Std.Usize)
  (signers : Slice Std.Usize) (label : streams.Label) (x : Slice Std.U32)
  (layer : Slice (Array Std.U8 32#usize)) :
  Result (Slice Std.U32)
  := do
  loop
    (fun (iter1, x1) => hand.hide_loop.body me signers label layer iter1 x1)
    (iter, x)

/-- [outside_tables::hand::hide]:
    Source: 'outside-tables/src/hand.rs' -/
def _root_.outside_tables.hand.hide
  (p : ((Slice (Array Std.U8 32#usize)) × Std.Usize))
  (signers : Slice Std.Usize) (label : streams.Label) (x : Slice Std.U32) :
  Result (Slice Std.U32)
  := do
  let (layer, me) := p
  let i := Slice.len signers
  hand.hide_loop { start := 0#usize, «end» := i } me signers label x layer

/-- [outside_tables::hand::first]: loop body 0:
    Source: 'outside-tables/src/hand.rs' -/
@[rust_loop_body]
def _root_.outside_tables.hand.first_loop.body
  (x : Slice Std.U64) (len : Std.Usize) (i : Std.Usize)
  («by» : Array (Array Std.U64 8#usize) 8#usize)
  (iter : core.ops.range.Range Std.Usize) (out : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64) Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some d =>
    let i1 ← d * len
    let i2 ← i1 + i
    let i3 ← Slice.index_usize x i2
    let a ← Array.index_usize «by» d
    let i4 ← Array.index_usize a 0#usize
    let i5 ← lift (core.num.U64.wrapping_mul i3 i4)
    let out1 ← lift (core.num.U64.wrapping_add out i5)
    ok (cont (iter1, out1))

/-- [outside_tables::hand::first]: loop 0:
    Source: 'outside-tables/src/hand.rs' -/
@[rust_loop]
def _root_.outside_tables.hand.first_loop
  (iter : core.ops.range.Range Std.Usize) (x : Slice Std.U64) (len : Std.Usize)
  (i : Std.Usize) («by» : Array (Array Std.U64 8#usize) 8#usize)
  (out : Std.U64) :
  Result Std.U64
  := do
  loop
    (fun (iter1, out1) => hand.first_loop.body x len i «by» iter1 out1)
    (iter, out)

/-- [outside_tables::hand::first]:
    Source: 'outside-tables/src/hand.rs' -/
def _root_.outside_tables.hand.first
  (x : Slice Std.U64) (p : (Std.Usize × Std.Usize)) (i : Std.Usize)
  («by» : Array (Array Std.U64 8#usize) 8#usize) :
  Result Std.U64
  := do
  let (m, len) := p
  hand.first_loop { start := 0#usize, «end» := m } x len i «by» 0#u64

/-- [outside_tables::hand::rounded]:
    Source: 'outside-tables/src/hand.rs' -/
def _root_.outside_tables.hand.rounded
  (a : Std.U64) (e : Std.I64) (n : Std.Usize) : Result Std.U32 := do
  let i ← seed_engine.gr.mask n
  let i1 ← lift (a &&& i)
  let i2 ← lift (UScalar.cast .U64 mldsa.ring.Q)
  let i3 ← lift (core.num.U64.wrapping_mul i1 i2)
  let centre ← lift (UScalar.hcast .I64 i3)
  let i4 ← lift (core.num.I64.wrapping_add centre e)
  let i5 ← n - 1#usize
  let i6 ← 1#i64 <<< i5
  let i7 ← lift (core.num.I64.wrapping_add i4 i6)
  let i8 ← i7 >>> n
  mldsa.ring.reduce_signed i8

/-- [outside_tables::hand::noise]: loop body 0:
    Source: 'outside-tables/src/hand.rs' -/
@[rust_loop_body]
def _root_.outside_tables.hand.noise_loop.body
  (x : Slice Std.U64) (part : Std.Usize)
  (drawn : moulin_core.secret.Secret (alloc.vec.Vec Std.I64))
  (e : seed_engine.small.Small) (n : Std.Usize) (scale : Std.U64)
  («by» : Array (Array Std.U64 8#usize) 8#usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Array.index_usize frazil.profile.PLACES part
    let i2 ← hand.first x (e.m, i1) i «by»
    let i3 ← lift (core.num.U64.wrapping_mul i2 scale)
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        I64.Insts.ZeroizeDefaultIsZeroes) drawn
    let i4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64) v i
    let i5 ← hand.rounded i3 i4 n
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
        out i
    let out1 := index_mut_back i5
    ok (cont (iter1, out1))

/-- [outside_tables::hand::noise]: loop 0:
    Source: 'outside-tables/src/hand.rs' -/
@[rust_loop]
def _root_.outside_tables.hand.noise_loop
  (iter : core.ops.range.Range Std.Usize) (x : Slice Std.U64)
  (part : Std.Usize)
  (drawn : moulin_core.secret.Secret (alloc.vec.Vec Std.I64))
  (e : seed_engine.small.Small) (n : Std.Usize) (scale : Std.U64)
  (out : alloc.vec.Vec Std.U32) («by» : Array (Array Std.U64 8#usize) 8#usize)
  :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1) => hand.noise_loop.body x part drawn e n scale «by»
      iter1 out1)
    (iter, out)

/-- [outside_tables::hand::noise]:
    Source: 'outside-tables/src/hand.rs' -/
def _root_.outside_tables.hand.noise
  (share : key.Share) (x : Slice Std.U64) (p : (Std.Usize × Std.Usize))
  (makers : Slice Std.Usize) (seed : Array Std.U8 64#usize) :
  Result (alloc.vec.Vec Std.U32)
  := do
  let (part, slot) := p
  let i ← lift (UScalar.cast .U64 part)
  let «from» ← 4#u64 * i
  let s ← lift (Array.to_slice seed)
  let s1 ← lift (Array.to_slice (Std.Array.empty Std.U8))
  let s2 ← moulin_core.hash.seeded s s1 «from»
  let s3 ← lift (Array.to_slice seed)
  let s4 ← lift (Array.to_slice (Std.Array.empty Std.U8))
  let i1 ← «from» + 1#u64
  let s5 ← moulin_core.hash.seeded s3 s4 i1
  let s6 ← lift (Array.to_slice seed)
  let s7 ← lift (Array.to_slice (Std.Array.empty Std.U8))
  let i2 ← «from» + 2#u64
  let s8 ← moulin_core.hash.seeded s6 s7 i2
  let s9 ← lift (Array.to_slice seed)
  let s10 ← lift (Array.to_slice (Std.Array.empty Std.U8))
  let i3 ← «from» + 3#u64
  let s11 ← moulin_core.hash.seeded s9 s10 i3
  let i4 := Slice.len makers
  let i5 ← i4 - share.record.profile.inner.f
  let g ← frazil.commit.noise share.record.profile.inner part i5
  let i6 ← Array.index_usize frazil.profile.PLACES part
  let drawn ←
    moulin_core.gauss.sample (Array.make 4#usize [ s2, s5, s8, s11 ]) g i6
  let e ← frazil.profile.Profile.small share.record.profile.inner
  let n ← frazil.profile.Profile.ring share.record.profile.inner part
  let scale ← frazil.profile.Profile.scale share.record.profile.inner part
  let i7 ← Array.index_usize frazil.profile.PLACES part
  let out ← alloc.vec.from_elem core.clone.CloneU32 0#u32 i7
  let i8 ← profile.set makers
  let i9 ← frazil.profile.Profile.slot share.record.profile.inner slot
  let a ← seed_engine.gr.lagrange e i8 share.me i9
  let «by» ← seed_engine.gr.columns e a
  let i10 := alloc.vec.Vec.len out
  hand.noise_loop { start := 0#usize, «end» := i10 } x part drawn e n scale out
    «by»

/-- [outside_tables::hand::pad]: loop body 0:
    Source: 'outside-tables/src/hand.rs' -/
@[rust_loop_body]
def _root_.outside_tables.hand.pad_loop.body
  (me : Std.Usize) (vector : Std.U8) (makers : Slice Std.Usize)
  (layer : Slice (Array Std.U8 32#usize)) («name» : view.Name)
  (iter : core.ops.range.Range Std.Usize) (x : Slice Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U32))
    (Slice Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some i =>
    let l ← Slice.index_usize makers i
    let i1 ← Slice.index_usize makers i
    if l != me
    then
      let (low, tail) ←
        if me < i1
        then
          do
          let i2 ← lift (UScalar.cast .U8 me)
          let i3 ← lift (UScalar.cast .U8 l)
          ok (true, (Array.make 3#usize [ vector, i2, i3 ] : Array Std.U8
            3#usize))
        else
          do
          let i2 ← lift (UScalar.cast .U8 l)
          let i3 ← lift (UScalar.cast .U8 me)
          ok (false, (Array.make 3#usize [ vector, i2, i3 ] : Array Std.U8
            3#usize))
      let a ← Slice.index_usize layer l
      let a1 ← view.Name.bytes «name»
      let s ← lift (Array.to_slice a1)
      let s1 ← lift (Array.to_slice tail)
      let s2 ← lift (Array.to_slice (Array.make 2#usize [ s, s1 ]))
      let s3 ← seed_engine.hash.prf a (Rust.toStr "frazil-outside/makers") s2
      let (_, x1) ← streams.mix_q s3 x low
      ok (cont (iter1, x1))
    else ok (cont (iter1, x))

/-- [outside_tables::hand::pad]: loop 0:
    Source: 'outside-tables/src/hand.rs' -/
@[rust_loop]
def _root_.outside_tables.hand.pad_loop
  (iter : core.ops.range.Range Std.Usize) (me : Std.Usize) (vector : Std.U8)
  (makers : Slice Std.Usize) (x : Slice Std.U32)
  (layer : Slice (Array Std.U8 32#usize)) («name» : view.Name) :
  Result (Slice Std.U32)
  := do
  loop
    (fun (iter1, x1) => hand.pad_loop.body me vector makers layer «name» iter1
      x1)
    (iter, x)

/-- [outside_tables::hand::pad]:
    Source: 'outside-tables/src/hand.rs' -/
def _root_.outside_tables.hand.pad
  (p : ((Slice (Array Std.U8 32#usize)) × Std.Usize))
  (p1 : (view.Name × Std.U8)) (makers : Slice Std.Usize) (without : Std.U64)
  (x : Slice Std.U32) :
  Result (Slice Std.U32)
  := do
  let (layer, me) := p
  let («name», vector) := p1
  let i ← rule.MAKER_PADS
  let b ← rule.holds without i
  let count ← if b
              then ok (Slice.len makers)
              else ok 0#usize
  hand.pad_loop { start := 0#usize, «end» := count } me vector makers x layer
    «name»

/-- [outside_tables::hand::tokens]: loop body 0:
    Source: 'outside-tables/src/hand.rs' -/
@[rust_loop_body]
def _root_.outside_tables.hand.tokens_loop.body
  (me : Std.Usize) (signers : Slice Std.Usize) («name» : view.Name)
  (without : Std.U64) (layer : Slice (Array Std.U8 32#usize))
  (iter : core.ops.range.Range Std.Usize) (out : forms.Both) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × forms.Both)
    forms.Both)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Slice.index_usize signers i
    let a ← Slice.index_usize layer i1
    let i2 ← Slice.index_usize signers i
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut out.p)
    let (s1, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut out.k)
    let (s2, s3) ← streams.tokens a «name» (me, i2) without s s1
    let v := deref_mut_back1 s3
    let v1 := deref_mut_back s2
    ok (cont (iter1, { p := v1, k := v }))

/-- [outside_tables::hand::tokens]: loop 0:
    Source: 'outside-tables/src/hand.rs' -/
@[rust_loop]
def _root_.outside_tables.hand.tokens_loop
  (iter : core.ops.range.Range Std.Usize) (me : Std.Usize)
  (signers : Slice Std.Usize) («name» : view.Name) (without : Std.U64)
  (layer : Slice (Array Std.U8 32#usize)) (out : forms.Both) :
  Result forms.Both
  := do
  loop
    (fun (iter1, out1) => hand.tokens_loop.body me signers «name» without layer
      iter1 out1)
    (iter, out)

/-- [outside_tables::hand::tokens]:
    Source: 'outside-tables/src/hand.rs' -/
def _root_.outside_tables.hand.tokens
  (p : ((Slice (Array Std.U8 32#usize)) × Std.Usize))
  (signers : Slice Std.Usize) («name» : view.Name) (without : Std.U64) :
  Result forms.Both
  := do
  let (layer, me) := p
  let out ← forms.Both.zeros (Array.make 2#usize [ 6#usize, 2#usize ])
  let i := Slice.len signers
  hand.tokens_loop { start := 0#usize, «end» := i } me signers «name» without
    layer out

/-- [outside_tables::hand::image]:
    Source: 'outside-tables/src/hand.rs' -/
def _root_.outside_tables.hand.image
  (group : frazil.key.Group) (y : Slice Std.U32) :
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
  let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU32 s1 y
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

/-- [outside_tables::hand::nonce]:
    Source: 'outside-tables/src/hand.rs' -/
def _root_.outside_tables.hand.nonce
  (share : key.Share) (made : batch.Made) (y : Std.Usize)
  (makers : Slice Std.Usize) (fresh : Array Std.U8 48#usize) :
  Result ((zeroize.Zeroizing (alloc.vec.Vec Std.U32)) × (zeroize.Zeroizing
    (alloc.vec.Vec Std.U32)))
  := do
  let s ← lift (Array.to_slice fresh)
  let s1 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) share.own ()
  let i ← lift (UScalar.cast .U8 share.me)
  let s2 ← lift (Array.to_slice (Array.make 1#usize [ i ]))
  let s3 ← lift (Array.to_slice made.digest)
  let a ← view.Name.bytes { rid := made.rid, kind := 0#u8, index := y }
  let s4 ← lift (Array.to_slice a)
  let s5 ← lift (Array.to_slice (Array.make 5#usize [ s, s1, s2, s3, s4 ]))
  let a1 ← seed_engine.hash.digest (Rust.toStr "frazil-outside/noise") s5
  let seed ←
    zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 64#usize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a1
  let a2 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
      (alloc.vec.Vec Std.U64) 2#usize)) made.x y
  let v ← Array.index_usize a2 1#usize
  let s6 := alloc.vec.Vec.deref v
  let i1 ← profile.Profile.slots share.record.profile
  let i2 ← y % i1
  let a3 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (Array.Insts.ZeroizeZeroize
      64#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) seed
  let v1 ← hand.noise share s6 (1#usize, i2) makers a3
  let narrow ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) v1
  let i3 ← Array.index_usize share.record.profile.makers 0#usize
  let first ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.Usize) makers { «end» := i3 }
  let b ← core.slice.Slice.contains core.cmp.PartialEqUsize first share.me
  if b
  then
    let a4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
        (alloc.vec.Vec Std.U64) 2#usize)) made.x y
    let v2 ← Array.index_usize a4 0#usize
    let s7 := alloc.vec.Vec.deref v2
    let i4 ← profile.Profile.slots share.record.profile
    let i5 ← y % i4
    let a5 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 64#usize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) seed
    let v3 ← hand.noise share s7 (0#usize, i5) first a5
    let wide ←
      zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) v3
    let v4 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) wide
    let s8 := alloc.vec.Vec.deref v4
    let z ← hand.image share.record.group s8
    let v5 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
        256#usize (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)))
        z
    let s9 := alloc.vec.Vec.deref v5
    let s10 ← core.slice.SliceArray.as_flattened s9
    let (v6, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) narrow
    let (s11, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v6)
    let s12 ← hand.scaled s10 1#u32 s11
    let v7 := deref_mut_back1 s12
    let narrow1 := deref_mut_back v7
    ok (wide, narrow1)
  else
    let z ←
      zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes))
        (alloc.vec.Vec.new Std.U32)
    ok (z, narrow)

/-- [outside_tables::hand::tops]: loop body 0:
    Source: 'outside-tables/src/hand.rs' -/
@[rust_loop_body]
def _root_.outside_tables.hand.tops_loop.body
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

/-- [outside_tables::hand::tops]: loop 0:
    Source: 'outside-tables/src/hand.rs' -/
@[rust_loop]
def _root_.outside_tables.hand.tops_loop
  (iter : core.ops.range.Range Std.Usize) (x : Slice Std.U32)
  (digits : Std.Usize) :
  Result (Slice Std.U32)
  := do
  loop
    (fun (iter1, x1) => hand.tops_loop.body digits iter1 x1)
    (iter, x)

/-- [outside_tables::hand::tops]:
    Source: 'outside-tables/src/hand.rs' -/
def _root_.outside_tables.hand.tops
  (x : Slice Std.U32) (digits : Std.Usize) : Result (Slice Std.U32) := do
  let i := Slice.len x
  hand.tops_loop { start := 0#usize, «end» := i } x digits

/-- [outside_tables::hand::cover]:
    Source: 'outside-tables/src/hand.rs' -/
def _root_.outside_tables.hand.cover
  (p : (key.Share × (Slice (Array Std.U8 32#usize))))
  (signers : Slice Std.Usize) (p1 : (view.Name × forms.Both))
  (without : Std.U64) (y : Slice Std.U32) :
  Result (Slice Std.U32)
  := do
  let (share, layer) := p
  let («name», tokens) := p1
  let y1 ← hand.hide (layer, share.me) signers (streams.Label.Hand «name») y
  let s := alloc.vec.Vec.deref tokens.p
  let k ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice seed_engine.k.K)
      tokens.k 1#usize
  let s1 ← streams.cover share.record.kid «name» share.me (s, k) without
  let (_, y2) ← streams.mix_q s1 y1 false
  ok y2

/-- [outside_tables::hand::terms]:
    Source: 'outside-tables/src/hand.rs' -/
def _root_.outside_tables.hand.terms
  (p : (key.Share × (Slice (Array Std.U8 32#usize))))
  (t : (batch.Made × Std.Usize × (Array Std.U8 48#usize)))
  (p1 : ((Slice Std.Usize) × (Slice Std.Usize))) (tokens : forms.Both)
  (without : Std.U64) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let (share, layer) := p
  let (made, y, fresh) := t
  let (makers, signers) := p1
  let (wide, narrow) ← hand.nonce share made y makers fresh
  let (v, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes)) narrow
  let (s, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v)
  let s1 ←
    hand.pad (layer, share.me) ({ rid := made.rid, kind := 0#u8, index := y },
      streams.NARROW) makers without s
  let v1 := deref_mut_back1 s1
  let narrow1 := deref_mut_back v1
  let (v2, deref_mut_back2) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes)) narrow1
  let (s2, deref_mut_back3) ← lift (alloc.vec.Vec.deref_mut v2)
  let s3 ← hand.tops s2 share.record.profile.digits
  let v3 := deref_mut_back3 s3
  let narrow2 := deref_mut_back2 v3
  let v4 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes)) narrow2
  let s4 := alloc.vec.Vec.deref v4
  ct.open_slice core.marker.CopyU32 s4
  let v5 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes)) narrow2
  let s5 := alloc.vec.Vec.deref v5
  let out1 ← seed_engine.wire.put_values out s5 share.record.profile.digits
  let i ← Array.index_usize share.record.profile.makers 0#usize
  let s6 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.Usize) makers { «end» := i }
  let b ← core.slice.Slice.contains core.cmp.PartialEqUsize s6 share.me
  if b
  then
    let i1 ← Array.index_usize share.record.profile.makers 0#usize
    let s7 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.Usize) makers
        { «end» := i1 }
    let (v6, deref_mut_back4) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) wide
    let (s8, deref_mut_back5) ← lift (alloc.vec.Vec.deref_mut v6)
    let s9 ←
      hand.pad (layer, share.me)
        ({ rid := made.rid, kind := 0#u8, index := y }, streams.LONG) s7
        without s8
    let i2 ← profile.Profile.keepers share.record.profile
    let s10 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.Usize) makers
        { «end» := i2 }
    let b1 ← core.slice.Slice.contains core.cmp.PartialEqUsize s10 share.me
    let wide1 ←
      if b1
      then
        do
        let v7 := deref_mut_back5 s9
        let wide2 := deref_mut_back4 v7
        let (v8, deref_mut_back6) ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
            (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
            U32.Insts.ZeroizeDefaultIsZeroes)) wide2
        let (s11, deref_mut_back7) ← lift (alloc.vec.Vec.deref_mut v8)
        let s12 ←
          hand.cover p signers ({ rid := made.rid, kind := 0#u8, index := y },
            tokens) without s11
        let v9 := deref_mut_back7 s12
        ok (deref_mut_back6 v9)
      else let v7 := deref_mut_back5 s9
           ok (deref_mut_back4 v7)
    let v7 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) wide1
    let s11 := alloc.vec.Vec.deref v7
    ct.open_slice core.marker.CopyU32 s11
    let v8 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) wide1
    let s12 := alloc.vec.Vec.deref v8
    seed_engine.wire.put_values out1 s12 23#usize
  else ok out1

/-- [outside_tables::hand::add_locked]: loop body 0:
    Source: 'outside-tables/src/hand.rs' -/
@[rust_loop_body]
def _root_.outside_tables.hand.add_locked_loop.body
  (u : Std.U64) (lock : Slice Std.U64) (iter : core.ops.range.Range Std.Usize)
  («to» : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «to»)
  | some c =>
    let i ← Slice.index_usize «to» c
    let i1 ← Slice.index_usize lock c
    let i2 ← seed_engine.large.mul u i1
    let i3 ← seed_engine.large.add i i2
    let s ← Slice.update «to» c i3
    ok (cont (iter1, s))

/-- [outside_tables::hand::add_locked]: loop 0:
    Source: 'outside-tables/src/hand.rs' -/
@[rust_loop]
def _root_.outside_tables.hand.add_locked_loop
  (iter : core.ops.range.Range Std.Usize) (u : Std.U64) (lock : Slice Std.U64)
  («to» : Slice Std.U64) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, to1) => hand.add_locked_loop.body u lock iter1 to1)
    (iter, «to»)

/-- [outside_tables::hand::add_locked]:
    Source: 'outside-tables/src/hand.rs' -/
@[reducible]
def _root_.outside_tables.hand.add_locked
  (u : Std.U64) (lock : Slice Std.U64) («to» : Slice Std.U64) :
  Result (Slice Std.U64)
  := do
  hand.add_locked_loop { start := 0#usize, «end» := 4#usize } u lock «to»

/-- [outside_tables::hand::pack]: loop body 0:
    Source: 'outside-tables/src/hand.rs' -/
@[rust_loop_body]
def _root_.outside_tables.hand.pack_loop.body
  (v : alloc.vec.Vec forms.Both) (u : Slice Std.U64) (s : Std.Usize)
  (p : profile.Profile) («by» : Std.U64)
  (iter : core.ops.range.Range Std.Usize) (wires : Slice Std.U64)
  (products : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64) ×
    (Slice Std.U64)) ((Slice Std.U64) × (Slice Std.U64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (wires, products))
  | some t =>
    let i ← profile.Profile.slots p
    let i1 ← i * t
    let i2 ← i1 + s
    let i3 ← Slice.index_usize u i2
    let x ← seed_engine.large.mul i3 «by»
    let i4 ← Slice.index_usize wires t
    let i5 ← seed_engine.large.add i4 x
    let s1 ← Slice.update wires t i5
    let b ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice forms.Both) v
        s
    let s2 := alloc.vec.Vec.deref b.p
    let i6 ← 4#usize * t
    let (s3, index_mut_back) ←
      core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U64) products
        { start := i6 }
    let s4 ← hand.add_locked x s2 s3
    let products1 := index_mut_back s4
    ok (cont (iter1, s1, products1))

/-- [outside_tables::hand::pack]: loop 0:
    Source: 'outside-tables/src/hand.rs' -/
@[rust_loop]
def _root_.outside_tables.hand.pack_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec forms.Both)
  (u : Slice Std.U64) (s : Std.Usize) (wires : Slice Std.U64)
  (products : Slice Std.U64) (p : profile.Profile) («by» : Std.U64) :
  Result ((Slice Std.U64) × (Slice Std.U64))
  := do
  loop
    (fun (iter1, wires1, products1) => hand.pack_loop.body v u s p «by» iter1
      wires1 products1)
    (iter, wires, products)

/-- [outside_tables::hand::pack]:
    Source: 'outside-tables/src/hand.rs' -/
def _root_.outside_tables.hand.pack
  (share : key.Share) (u : Slice Std.U64) (s : Std.Usize)
  (wires : Slice Std.U64) (products : Slice Std.U64) :
  Result ((Slice Std.U64) × (Slice Std.U64))
  := do
  let («by», _) ← streams.indicator share.record.profile s share.me
  let i ← profile.Profile.slots share.record.profile
  let i1 ← 256#usize + i
  let i2 ← i1 - 1#usize
  let i3 ← i2 - s
  let i4 ← profile.Profile.slots share.record.profile
  let i5 ← i3 / i4
  hand.pack_loop { start := 0#usize, «end» := i5 } share.locks u s wires
    products share.record.profile «by»

/-- [outside_tables::hand::second]: loop body 0:
    Source: 'outside-tables/src/hand.rs' -/
@[rust_loop_body]
def _root_.outside_tables.hand.second_loop.body
  (y : Std.Usize) (p : profile.Profile) (g : frazil.key.Group)
  (a : Array Std.U8 64#usize) (a1 : Array Std.U8 64#usize)
  (a2 : Array Std.U8 64#usize) (i : Std.Usize) (a3 : Array Std.U8 32#usize)
  (v : alloc.vec.Vec Std.U32) (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U64))
  (v2 : alloc.vec.Vec Std.U64) (v3 : alloc.vec.Vec forms.Both)
  (a4 : Array Std.U8 64#usize) (v4 : alloc.vec.Vec (alloc.vec.Vec Std.U64))
  (iter : core.ops.range.Range Std.Usize) (wires : forms.Both)
  (products : forms.Both) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × forms.Both ×
    forms.Both) (forms.Both × forms.Both))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (wires, products))
  | some s =>
    let v5 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U64)) v4 y
    let s1 := alloc.vec.Vec.deref v5
    let (s2, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut wires.p)
    let (s3, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut products.p)
    let (s4, s5) ←
      hand.pack
        {
          record :=
            { profile := p, group := g, tie := a, kid := a1, «name» := a2 },
          me := i,
          own := a3,
          s1 := v,
          ring := v1,
          gamma := v2,
          locks := v3,
          bound := a4
        } s1 s s2 s3
    let v6 := deref_mut_back1 s5
    let v7 := deref_mut_back s4
    ok (cont (iter1, { wires with p := v7 }, { products with p := v6 }))

/-- [outside_tables::hand::second]: loop 0:
    Source: 'outside-tables/src/hand.rs' -/
@[rust_loop]
def _root_.outside_tables.hand.second_loop
  (iter : core.ops.range.Range Std.Usize) (y : Std.Usize) (p : profile.Profile)
  (g : frazil.key.Group) (a : Array Std.U8 64#usize)
  (a1 : Array Std.U8 64#usize) (a2 : Array Std.U8 64#usize) (i : Std.Usize)
  (a3 : Array Std.U8 32#usize) (v : alloc.vec.Vec Std.U32)
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U64)) (v2 : alloc.vec.Vec Std.U64)
  (v3 : alloc.vec.Vec forms.Both) (a4 : Array Std.U8 64#usize)
  (v4 : alloc.vec.Vec (alloc.vec.Vec Std.U64)) (wires : forms.Both)
  (products : forms.Both) :
  Result (forms.Both × forms.Both)
  := do
  loop
    (fun (iter1, wires1, products1) => hand.second_loop.body y p g a a1 a2 i a3
      v v1 v2 v3 a4 v4 iter1 wires1 products1)
    (iter, wires, products)

/-- [outside_tables::hand::second]:
    Source: 'outside-tables/src/hand.rs' -/
def _root_.outside_tables.hand.second
  (p : (key.Share × (Slice (Array Std.U8 32#usize))))
  (signers : Slice Std.Usize) (p1 : (batch.Made × Std.Usize))
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let (share, layer) := p
  let (made, y) := p1
  let i ← profile.Profile.rows share.record.profile
  let wires ← forms.Both.zeros (Array.make 2#usize [ i, 0#usize ])
  let i1 ← profile.Profile.rows share.record.profile
  let i2 ← 4#usize * i1
  let products ← forms.Both.zeros (Array.make 2#usize [ i2, 0#usize ])
  let i3 ← profile.Profile.slots share.record.profile
  let (wires1, products1) ←
    hand.second_loop { start := 0#usize, «end» := i3 } y share.record.profile
      share.record.group share.record.tie share.record.kid share.record.name
      share.me share.own share.s1 share.ring share.gamma share.locks
      share.bound made.u wires products
  let v ← profile.Profile.senders share.record.profile made.order.turn y
  let s := alloc.vec.Vec.deref v
  let b ← core.slice.Slice.contains core.cmp.PartialEqUsize s share.me
  let out1 ←
    if b
    then
      hand.row (layer, share.me) signers (streams.Label.Hand
        { rid := made.rid, kind := 0#u8, index := y }, streams.WIRES) wires1
        out
    else ok out
  hand.row (layer, share.me) signers (streams.Label.Hand
    { rid := made.rid, kind := 0#u8, index := y }, streams.PRODUCTS) products1
    out1

/-- [outside_tables::hand::wrap]:
    Source: 'outside-tables/src/hand.rs' -/
def _root_.outside_tables.hand.wrap
  (p : (key.Share × (Slice (Array Std.U8 32#usize))))
  (signers : Slice Std.Usize) (p1 : (view.Name × forms.Both))
  (out : alloc.vec.Vec Std.U8) (shown : alloc.vec.Vec Std.U8) :
  Result ((alloc.vec.Vec Std.U8) × (alloc.vec.Vec Std.U8))
  := do
  let (share, layer) := p
  let («name», tokens) := p1
  let i ← profile.Profile.keepers share.record.profile
  let i1 ← 2#usize * i
  let wraps ← forms.Both.zeros (Array.make 2#usize [ 0#usize, i1 ])
  let s := alloc.vec.Vec.deref tokens.p
  let s1 ← streams.wrap share.record.kid «name» share.me s
  let (s2, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut wraps.k)
  let (_, s3) ← streams.mix_k s1 s2
  let a := Array.repeat 2#usize streams.WRAP
  let v := deref_mut_back s3
  let out1 ←
    hand.row (layer, share.me) signers (streams.Label.Hand «name», a)
      { wraps with k := v } out
  let k ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice seed_engine.k.K)
      tokens.k 0#usize
  let a1 ← streams.show share.record.kid «name» share.me 0#usize k
  let s4 ← lift (Array.to_slice a1)
  let shown1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 shown s4
  let k1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice seed_engine.k.K)
      tokens.k 1#usize
  let a2 ← streams.show share.record.kid «name» share.me 1#usize k1
  let s5 ← lift (Array.to_slice a2)
  let shown2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 shown1 s5
  ok (out1, shown2)

/-- [outside_tables::hand::attempt]:
    Source: 'outside-tables/src/hand.rs' -/
def _root_.outside_tables.hand.attempt
  (p : (key.Share × (Slice (Array Std.U8 32#usize))))
  (t : (batch.Made × Std.Usize × (Array Std.U8 48#usize)))
  (signers : Slice Std.Usize) (without : Std.U64) (out : alloc.vec.Vec Std.U8)
  (shown : alloc.vec.Vec Std.U8) :
  Result ((alloc.vec.Vec Std.U8) × (alloc.vec.Vec Std.U8))
  := do
  let (share, layer) := p
  let (made, y, _) := t
  let makers ← profile.Profile.makers_of share.record.profile made.order.turn y
  let i ← profile.Profile.keepers share.record.profile
  let s ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.Usize) makers { «end» := i }
  let keeps ← core.slice.Slice.contains core.cmp.PartialEqUsize s share.me
  let count ← if keeps
              then ok (Slice.len signers)
              else ok 0#usize
  let s1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.Usize) signers { «end» := count }
  let tokens ←
    hand.tokens (layer, share.me) s1
      { rid := made.rid, kind := 0#u8, index := y } without
  let s2 := alloc.vec.Vec.deref makers
  let b ← core.slice.Slice.contains core.cmp.PartialEqUsize s2 share.me
  let out1 ←
    if b
    then
      let s3 := alloc.vec.Vec.deref makers
      hand.terms p t (s3, signers) tokens without out
    else ok out
  let out2 ← hand.second p signers (made, y) out1
  if keeps
  then
    hand.wrap p signers ({ rid := made.rid, kind := 0#u8, index := y }, tokens)
      out2 shown
  else ok (out2, shown)

/-- [outside_tables::hand::guarded]: loop body 0:
    Source: 'outside-tables/src/hand.rs' -/
@[rust_loop_body]
def _root_.outside_tables.hand.guarded_loop.body
  (wires : forms.Both) (lock : seed_engine.k.K)
  (iter : core.ops.range.Range Std.Usize) (out : forms.Both) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × forms.Both)
    forms.Both)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← 6#usize * i
    let i2 ← 4#usize + i1
    let (s, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeFromUsizeSlice
        Std.U64) out.p { start := i2 }
    let (s1, index_mut_back1) ←
      core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U64) s
        { «end» := 6#usize }
    let i3 ← 8#usize * i
    let i4 ← 5#usize + i3
    let s2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
        Std.U64) wires.p { start := i4 }
    let s3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U64)
        wires.p { start := 1#usize, «end» := 5#usize }
    let a ← four.circ s2 s3
    let s4 ← lift (Array.to_slice a)
    let s5 ← core.slice.Slice.copy_from_slice core.marker.CopyU64 s1 s4
    let i5 ← 2#usize * i
    let i6 ← 1#usize + i5
    let k ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        seed_engine.k.K) wires.k i6
    let k1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        seed_engine.k.K) wires.k 0#usize
    let k2 ← seed_engine.k.K.plus k1 lock
    let k3 ← seed_engine.k.K.times k k2
    let i7 ← 2#usize * i
    let (_, index_mut_back2) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        seed_engine.k.K) out.k i7
    let i8 ← 2#usize * i
    let i9 ← 2#usize + i8
    let k4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        seed_engine.k.K) wires.k i9
    let k5 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        seed_engine.k.K) wires.k 0#usize
    let k6 ← seed_engine.k.K.times k4 k5
    let v := index_mut_back2 k3
    let i10 ← 2#usize * i
    let i11 ← i10 + 1#usize
    let (_, index_mut_back3) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        seed_engine.k.K) v i11
    let v1 := index_mut_back3 k6
    let s6 := index_mut_back1 s5
    let v2 := index_mut_back s6
    ok (cont (iter1, { p := v2, k := v1 }))

/-- [outside_tables::hand::guarded]: loop 0:
    Source: 'outside-tables/src/hand.rs' -/
@[rust_loop]
def _root_.outside_tables.hand.guarded_loop
  (iter : core.ops.range.Range Std.Usize) (wires : forms.Both)
  (lock : seed_engine.k.K) (out : forms.Both) :
  Result forms.Both
  := do
  loop
    (fun (iter1, out1) => hand.guarded_loop.body wires lock iter1 out1)
    (iter, out)

/-- [outside_tables::hand::guarded]:
    Source: 'outside-tables/src/hand.rs' -/
@[reducible]
def _root_.outside_tables.hand.guarded
  (wires : forms.Both) (lock : seed_engine.k.K) (keepers : Std.Usize)
  (out : forms.Both) :
  Result forms.Both
  := do
  hand.guarded_loop { start := 0#usize, «end» := keepers } wires lock out

/-- [outside_tables::hand::locked]: loop body 0:
    Source: 'outside-tables/src/hand.rs' -/
@[rust_loop_body]
def _root_.outside_tables.hand.locked_loop0.body
  (lock : seed_engine.k.K) (z : Array seed_engine.k.K 8#usize)
  (iter : core.ops.range.Range Std.Usize) («by» : forms.Both) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × forms.Both)
    forms.Both)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «by»)
  | some c =>
    let k ← Array.index_usize z c
    let k1 ← seed_engine.k.K.times k lock
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        seed_engine.k.K) «by».k c
    let v := index_mut_back k1
    ok (cont (iter1, { «by» with k := v }))

/-- [outside_tables::hand::locked]: loop 0:
    Source: 'outside-tables/src/hand.rs' -/
@[rust_loop]
def _root_.outside_tables.hand.locked_loop0
  (iter : core.ops.range.Range Std.Usize) (lock : seed_engine.k.K)
  («by» : forms.Both) (z : Array seed_engine.k.K 8#usize) :
  Result forms.Both
  := do
  loop
    (fun (iter1, by1) => hand.locked_loop0.body lock z iter1 by1)
    (iter, «by»)

/-- [outside_tables::hand::locked]: loop body 2:
    Source: 'outside-tables/src/hand.rs' -/
@[rust_loop_body]
def _root_.outside_tables.hand.locked_loop1_loop0.body
  (bits : Slice Std.U8) (j : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (planes : forms.Both) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × forms.Both)
    forms.Both)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done planes)
  | some c =>
    let i ← Slice.index_usize bits j
    let i1 ← lift (UScalar.cast .U64 i)
    let i2 ← i1 >>> c
    let (k, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        seed_engine.k.K) planes.k c
    let i3 ← lift (i2 &&& 1#u64)
    let a ← Array.update k 0#usize i3
    let v := index_mut_back a
    ok (cont (iter1, { planes with k := v }))

/-- [outside_tables::hand::locked]: loop 2:
    Source: 'outside-tables/src/hand.rs' -/
@[rust_loop]
def _root_.outside_tables.hand.locked_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) (bits : Slice Std.U8)
  (planes : forms.Both) (j : Std.Usize) :
  Result forms.Both
  := do
  loop
    (fun (iter1, planes1) => hand.locked_loop1_loop0.body bits j iter1 planes1)
    (iter, planes)

/-- [outside_tables::hand::locked]: loop body 1:
    Source: 'outside-tables/src/hand.rs' -/
@[rust_loop_body]
def _root_.outside_tables.hand.locked_loop1.body
  (bits : Slice Std.U8) («by» : forms.Both)
  (iter : core.ops.range.Range Std.Usize) (out : Slice seed_engine.k.K)
  (planes : forms.Both) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    seed_engine.k.K) × forms.Both) (Slice seed_engine.k.K))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let planes1 ←
      hand.locked_loop1_loop0 { start := 0#usize, «end» := 8#usize } bits
        planes j
    let s := alloc.vec.Vec.deref «by».k
    let s1 := alloc.vec.Vec.deref planes1.k
    let k ← seed_engine.k.K.dot s s1
    let s2 ← Slice.update out j k
    ok (cont (iter1, s2, planes1))

/-- [outside_tables::hand::locked]: loop 1:
    Source: 'outside-tables/src/hand.rs' -/
@[rust_loop]
def _root_.outside_tables.hand.locked_loop1
  (iter : core.ops.range.Range Std.Usize) (bits : Slice Std.U8)
  (out : Slice seed_engine.k.K) («by» : forms.Both) (planes : forms.Both) :
  Result (Slice seed_engine.k.K)
  := do
  loop
    (fun (iter1, out1, planes1) => hand.locked_loop1.body bits «by» iter1 out1
      planes1)
    (iter, out, planes)

/-- [outside_tables::hand::locked]:
    Source: 'outside-tables/src/hand.rs' -/
def _root_.outside_tables.hand.locked
  (e : seed_engine.small.Small) (lock : seed_engine.k.K) (bits : Slice Std.U8)
  (out : Slice seed_engine.k.K) :
  Result (Slice seed_engine.k.K)
  := do
  let «by» ← forms.Both.zeros (Array.make 2#usize [ 0#usize, 8#usize ])
  let planes ← forms.Both.zeros (Array.make 2#usize [ 0#usize, 8#usize ])
  let z ← seed_engine.k.K.powers e
  let by1 ←
    hand.locked_loop0 { start := 0#usize, «end» := 8#usize } lock «by» z
  let i := Slice.len bits
  hand.locked_loop1 { start := 0#usize, «end» := i } bits out by1 planes

/-- [outside_tables::hand::products]: loop body 0:
    Source: 'outside-tables/src/hand.rs' -/
@[rust_loop_body]
def _root_.outside_tables.hand.products_loop.body
  (wires : forms.Both) (lock : forms.Both)
  (iter : core.ops.range.Range Std.Usize) (out : forms.Both) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × forms.Both)
    (forms.Both × forms.Both × forms.Both))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (wires, lock, out))
  | some c =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64)
        lock.p c
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64)
        wires.p 0#usize
    let i2 ← seed_engine.large.mul i i1
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64)
        out.p c
    let v := index_mut_back i2
    ok (cont (iter1, { out with p := v }))

/-- [outside_tables::hand::products]: loop 0:
    Source: 'outside-tables/src/hand.rs' -/
@[rust_loop]
def _root_.outside_tables.hand.products_loop
  (iter : core.ops.range.Range Std.Usize) (wires : forms.Both)
  (lock : forms.Both) (out : forms.Both) :
  Result (forms.Both × forms.Both × forms.Both)
  := do
  loop
    (fun (iter1, out1) => hand.products_loop.body wires lock iter1 out1)
    (iter, out)

/-- [outside_tables::hand::products]:
    Source: 'outside-tables/src/hand.rs' -/
def _root_.outside_tables.hand.products
  (share : key.Share) (wires : forms.Both) (bits : Slice Std.U8)
  (slot : Std.Usize) :
  Result forms.Both
  := do
  let lock ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice forms.Both)
      share.locks slot
  let a ← profile.Profile.products share.record.profile
  let out ← forms.Both.zeros a
  let (wires1, lock1, out1) ←
    hand.products_loop { start := 0#usize, «end» := 4#usize } wires lock out
  let k ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice seed_engine.k.K)
      lock1.k 0#usize
  let i ← profile.Profile.keepers share.record.profile
  let out2 ← hand.guarded wires1 k i out1
  let s ← frazil.profile.Profile.small share.record.profile.inner
  let k1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice seed_engine.k.K)
      lock1.k 0#usize
  let i1 ← profile.Profile.keepers share.record.profile
  let i2 ← 2#usize * i1
  let (s1, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeFromUsizeSlice
      seed_engine.k.K) out2.k { start := i2 }
  let s2 ← hand.locked s k1 bits s1
  let v := index_mut_back s2
  ok { out2 with k := v }

/-- [outside_tables::hand::bundle]: loop body 0:
    Source: 'outside-tables/src/hand.rs' -/
@[rust_loop_body]
def _root_.outside_tables.hand.bundle_loop.body
  (share : key.Share) (b : Std.Usize) (p : profile.Profile)
  (g : frazil.key.Group) (a : Array Std.U8 64#usize)
  (a1 : Array Std.U8 64#usize) (a2 : Array Std.U8 64#usize) (me : Std.Usize)
  (a3 : Array Std.U8 32#usize) (v : alloc.vec.Vec Std.U32)
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U64)) (v2 : alloc.vec.Vec Std.U64)
  (v3 : alloc.vec.Vec forms.Both) (a4 : Array Std.U8 64#usize)
  (v4 : alloc.vec.Vec forms.Both) (v5 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (p1 : profile.Profile) (iter : core.ops.range.Range Std.Usize)
  (wires : forms.Both) (all : forms.Both) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × forms.Both ×
    forms.Both) (forms.Both × forms.Both))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (wires, all))
  | some s =>
    let i ← profile.Profile.slots p1
    let i1 ← i * b
    let y ← i1 + s
    let «by» ← streams.indicator p1 s share.me
    let b1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice forms.Both) v4
        y
    let wires1 ← forms.Both.add wires b1 «by»
    let b2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice forms.Both) v4
        y
    let v6 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U8)) v5 y
    let s1 := alloc.vec.Vec.deref v6
    let b3 ←
      hand.products
        {
          record :=
            { profile := p, group := g, tie := a, kid := a1, «name» := a2 },
          me,
          own := a3,
          s1 := v,
          ring := v1,
          gamma := v2,
          locks := v3,
          bound := a4
        } b2 s1 s
    let all1 ← forms.Both.add all b3 «by»
    ok (cont (iter1, wires1, all1))

/-- [outside_tables::hand::bundle]: loop 0:
    Source: 'outside-tables/src/hand.rs' -/
@[rust_loop]
def _root_.outside_tables.hand.bundle_loop
  (share : key.Share) (iter : core.ops.range.Range Std.Usize) (b : Std.Usize)
  (p : profile.Profile) (g : frazil.key.Group) (a : Array Std.U8 64#usize)
  (a1 : Array Std.U8 64#usize) (a2 : Array Std.U8 64#usize) (me : Std.Usize)
  (a3 : Array Std.U8 32#usize) (v : alloc.vec.Vec Std.U32)
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U64)) (v2 : alloc.vec.Vec Std.U64)
  (v3 : alloc.vec.Vec forms.Both) (a4 : Array Std.U8 64#usize)
  (v4 : alloc.vec.Vec forms.Both) (v5 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (p1 : profile.Profile) (wires : forms.Both) (all : forms.Both) :
  Result (forms.Both × forms.Both)
  := do
  loop
    (fun (iter1, wires1, all1) => hand.bundle_loop.body share b p g a a1 a2 me
      a3 v v1 v2 v3 a4 v4 v5 p1 iter1 wires1 all1)
    (iter, wires, all)

/-- [outside_tables::hand::bundle]:
    Source: 'outside-tables/src/hand.rs' -/
def _root_.outside_tables.hand.bundle
  (p : (key.Share × (Slice (Array Std.U8 32#usize))))
  (signers : Slice Std.Usize) (p1 : (batch.Made × Std.Usize))
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let (share, layer) := p
  let (made, b) := p1
  let a ← profile.Profile.wires share.record.profile
  let wires ← forms.Both.zeros a
  let a1 ← profile.Profile.products share.record.profile
  let all ← forms.Both.zeros a1
  let i ← profile.Profile.slots share.record.profile
  let (wires1, all1) ←
    hand.bundle_loop share { start := 0#usize, «end» := i } b
      share.record.profile share.record.group share.record.tie share.record.kid
      share.record.name share.me share.own share.s1 share.ring share.gamma
      share.locks share.bound made.wires made.bits share.record.profile wires
      all
  let v ← profile.Profile.senders share.record.profile made.order.turn b
  let s := alloc.vec.Vec.deref v
  let b1 ← core.slice.Slice.contains core.cmp.PartialEqUsize s share.me
  let out1 ←
    if b1
    then
      hand.row (layer, share.me) signers (streams.Label.Hand
        { rid := made.rid, kind := view.KIT, index := b }, streams.WIRES)
        wires1 out
    else ok out
  hand.row (layer, share.me) signers (streams.Label.Hand
    { rid := made.rid, kind := view.KIT, index := b }, streams.PRODUCTS) all1
    out1

/-- [outside_tables::hand::sealed]: loop body 0:
    Source: 'outside-tables/src/hand.rs' -/
@[rust_loop_body]
def _root_.outside_tables.hand.sealed_loop.body
  (share : key.Share) (signers : Slice Std.Usize) («name» : view.Name)
  (layer : Slice (Array Std.U8 32#usize))
  (iter : core.ops.range.Range Std.Usize) (seed : forms.Both) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × forms.Both)
    forms.Both)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done seed)
  | some k =>
    let i ← Slice.index_usize signers k
    let a ← Slice.index_usize layer i
    let i1 ← Slice.index_usize signers k
    let s ←
      streams.stream a (streams.Label.Hand «name») streams.SEED share.me i1
    let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut seed.k)
    let (_, s2) ← streams.mix_k s s1
    let v := deref_mut_back s2
    ok (cont (iter1, { seed with k := v }))

/-- [outside_tables::hand::sealed]: loop 0:
    Source: 'outside-tables/src/hand.rs' -/
@[rust_loop]
def _root_.outside_tables.hand.sealed_loop
  (share : key.Share) (iter : core.ops.range.Range Std.Usize)
  (signers : Slice Std.Usize) («name» : view.Name)
  (layer : Slice (Array Std.U8 32#usize)) (seed : forms.Both) :
  Result forms.Both
  := do
  loop
    (fun (iter1, seed1) => hand.sealed_loop.body share signers «name» layer
      iter1 seed1)
    (iter, seed)

/-- [outside_tables::hand::sealed]:
    Source: 'outside-tables/src/hand.rs' -/
def _root_.outside_tables.hand.sealed
  (p : (key.Share × (Slice (Array Std.U8 32#usize))))
  (signers : Slice Std.Usize) («name» : view.Name) :
  Result (Array Std.U8 64#usize)
  := do
  let (share, layer) := p
  let seed ← forms.Both.zeros (Array.make 2#usize [ 0#usize, 1#usize ])
  let i := Slice.len signers
  let seed1 ←
    hand.sealed_loop share { start := 0#usize, «end» := i } signers «name»
      layer seed
  let v := alloc.vec.Vec.with_capacity Std.U8 32#usize
  let bytes ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v
  let k ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice seed_engine.k.K)
      seed1.k 0#usize
  let (v1, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) bytes
  let v2 ← seed_engine.k.K.encode k v1
  let bytes1 := deref_mut_back v2
  let v3 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) bytes1
  let s := alloc.vec.Vec.deref v3
  streams.commit share.record.kid «name» share.me s

/-- [outside_tables::hand::verdict]:
    Source: 'outside-tables/src/hand.rs' -/
def _root_.outside_tables.hand.verdict
  (key1 : Array Std.U8 32#usize) (rid : Array Std.U8 64#usize)
  (shown : Slice Std.U8) (p : (Std.Usize × Std.Usize)) (without : Std.U64) :
  Result (Array Std.U8 32#usize)
  := do
  let (a, j) := p
  let i ← rule.VERDICT
  let b ← rule.holds without i
  let shown1 ←
    if b
    then ok shown
    else ok (Array.to_slice (Std.Array.empty Std.U8))
  let s ← lift (Array.to_slice rid)
  let s1 ← lift (Array.to_slice (Array.make 1#usize [ shown1 ]))
  let a1 ← seed_engine.hash.digest (Rust.toStr "frazil-outside/shown") s1
  streams.mac key1 (Rust.toStr "frazil-outside/verdict") s a1 a j

/-- [outside_tables::hand::send]: loop body 0:
    Source: 'outside-tables/src/hand.rs' -/
@[rust_loop_body]
def _root_.outside_tables.hand.send_loop0.body
  (p : profile.Profile) (g : frazil.key.Group) (a : Array Std.U8 64#usize)
  (a1 : Array Std.U8 64#usize) (a2 : Array Std.U8 64#usize) (me : Std.Usize)
  (a3 : Array Std.U8 32#usize) (v : alloc.vec.Vec Std.U32)
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U64)) (v2 : alloc.vec.Vec Std.U64)
  (v3 : alloc.vec.Vec forms.Both) (a4 : Array Std.U8 64#usize)
  (layer : Slice (Array Std.U8 32#usize)) (a5 : Array Std.Usize 3#usize)
  (b : Bool) (i : Std.Usize) (i1 : Std.U64) (a6 : Array Std.U8 64#usize)
  (a7 : Array Std.U8 64#usize)
  (v4 : alloc.vec.Vec (Array (alloc.vec.Vec Std.U64) 2#usize))
  (v5 : alloc.vec.Vec (alloc.vec.Vec Std.U64)) (v6 : alloc.vec.Vec forms.Both)
  (v7 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (fresh : Array Std.U8 48#usize)
  (without : Std.U64) (signers : alloc.vec.Vec Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8)
  (shown : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8) × (alloc.vec.Vec Std.U8)) ((alloc.vec.Vec Std.U8) × (alloc.vec.Vec
    Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, shown))
  | some y =>
    let s := alloc.vec.Vec.deref signers
    let (out1, shown1) ←
      hand.attempt
        ({
           record :=
             { profile := p, group := g, tie := a, kid := a1, «name» := a2 },
           me,
           own := a3,
           s1 := v,
           ring := v1,
           gamma := v2,
           locks := v3,
           bound := a4
         }, layer)
        ({
           order := { counts := a5, short := b, turn := i, signers := i1 },
           rid := a6,
           digest := a7,
           x := v4,
           u := v5,
           wires := v6,
           bits := v7
         }, y, fresh) s without out shown
    ok (cont (iter1, out1, shown1))

/-- [outside_tables::hand::send]: loop 0:
    Source: 'outside-tables/src/hand.rs' -/
@[rust_loop]
def _root_.outside_tables.hand.send_loop0
  (iter : core.ops.range.Range Std.Usize) (p : profile.Profile)
  (g : frazil.key.Group) (a : Array Std.U8 64#usize)
  (a1 : Array Std.U8 64#usize) (a2 : Array Std.U8 64#usize) (me : Std.Usize)
  (a3 : Array Std.U8 32#usize) (v : alloc.vec.Vec Std.U32)
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U64)) (v2 : alloc.vec.Vec Std.U64)
  (v3 : alloc.vec.Vec forms.Both) (a4 : Array Std.U8 64#usize)
  (layer : Slice (Array Std.U8 32#usize)) (a5 : Array Std.Usize 3#usize)
  (b : Bool) (i : Std.Usize) (i1 : Std.U64) (a6 : Array Std.U8 64#usize)
  (a7 : Array Std.U8 64#usize)
  (v4 : alloc.vec.Vec (Array (alloc.vec.Vec Std.U64) 2#usize))
  (v5 : alloc.vec.Vec (alloc.vec.Vec Std.U64)) (v6 : alloc.vec.Vec forms.Both)
  (v7 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (fresh : Array Std.U8 48#usize)
  (without : Std.U64) (signers : alloc.vec.Vec Std.Usize)
  (out : alloc.vec.Vec Std.U8) (shown : alloc.vec.Vec Std.U8) :
  Result ((alloc.vec.Vec Std.U8) × (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, out1, shown1) => hand.send_loop0.body p g a a1 a2 me a3 v v1
      v2 v3 a4 layer a5 b i i1 a6 a7 v4 v5 v6 v7 fresh without signers iter1
      out1 shown1)
    (iter, out, shown)

/-- [outside_tables::hand::send]: loop body 1:
    Source: 'outside-tables/src/hand.rs' -/
@[rust_loop_body]
def _root_.outside_tables.hand.send_loop1.body
  (p : profile.Profile) (g : frazil.key.Group) (a : Array Std.U8 64#usize)
  (a1 : Array Std.U8 64#usize) (a2 : Array Std.U8 64#usize) (i : Std.Usize)
  (a3 : Array Std.U8 32#usize) (v : alloc.vec.Vec Std.U32)
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U64)) (v2 : alloc.vec.Vec Std.U64)
  (v3 : alloc.vec.Vec forms.Both) (a4 : Array Std.U8 64#usize)
  (layer : Slice (Array Std.U8 32#usize)) (a5 : Array Std.Usize 3#usize)
  (b : Bool) (i1 : Std.Usize) (i2 : Std.U64) (a6 : Array Std.U8 64#usize)
  (a7 : Array Std.U8 64#usize)
  (v4 : alloc.vec.Vec (Array (alloc.vec.Vec Std.U64) 2#usize))
  (v5 : alloc.vec.Vec (alloc.vec.Vec Std.U64)) (v6 : alloc.vec.Vec forms.Both)
  (v7 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (signers : alloc.vec.Vec Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some b1 =>
    let s := alloc.vec.Vec.deref signers
    let out1 ←
      hand.bundle
        ({
           record :=
             { profile := p, group := g, tie := a, kid := a1, «name» := a2 },
           me := i,
           own := a3,
           s1 := v,
           ring := v1,
           gamma := v2,
           locks := v3,
           bound := a4
         }, layer) s
        ({
           order := { counts := a5, short := b, turn := i1, signers := i2 },
           rid := a6,
           digest := a7,
           x := v4,
           u := v5,
           wires := v6,
           bits := v7
         }, b1) out
    ok (cont (iter1, out1))

/-- [outside_tables::hand::send]: loop 1:
    Source: 'outside-tables/src/hand.rs' -/
@[rust_loop]
def _root_.outside_tables.hand.send_loop1
  (iter : core.ops.range.Range Std.Usize) (p : profile.Profile)
  (g : frazil.key.Group) (a : Array Std.U8 64#usize)
  (a1 : Array Std.U8 64#usize) (a2 : Array Std.U8 64#usize) (i : Std.Usize)
  (a3 : Array Std.U8 32#usize) (v : alloc.vec.Vec Std.U32)
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U64)) (v2 : alloc.vec.Vec Std.U64)
  (v3 : alloc.vec.Vec forms.Both) (a4 : Array Std.U8 64#usize)
  (layer : Slice (Array Std.U8 32#usize)) (a5 : Array Std.Usize 3#usize)
  (b : Bool) (i1 : Std.Usize) (i2 : Std.U64) (a6 : Array Std.U8 64#usize)
  (a7 : Array Std.U8 64#usize)
  (v4 : alloc.vec.Vec (Array (alloc.vec.Vec Std.U64) 2#usize))
  (v5 : alloc.vec.Vec (alloc.vec.Vec Std.U64)) (v6 : alloc.vec.Vec forms.Both)
  (v7 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (signers : alloc.vec.Vec Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => hand.send_loop1.body p g a a1 a2 i a3 v v1 v2 v3 a4
      layer a5 b i1 i2 a6 a7 v4 v5 v6 v7 signers iter1 out1)
    (iter, out)

/-- [outside_tables::hand::send]: loop body 2:
    Source: 'outside-tables/src/hand.rs' -/
@[rust_loop_body]
def _root_.outside_tables.hand.send_loop2.body
  (share : key.Share) (p : profile.Profile) (g : frazil.key.Group)
  (a : Array Std.U8 64#usize) (a1 : Array Std.U8 64#usize)
  (a2 : Array Std.U8 64#usize) (i : Std.Usize) (a3 : Array Std.U8 32#usize)
  (v : alloc.vec.Vec Std.U32) (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U64))
  (v2 : alloc.vec.Vec Std.U64) (v3 : alloc.vec.Vec forms.Both)
  (a4 : Array Std.U8 64#usize) (layer : Slice (Array Std.U8 32#usize))
  (a5 : Array Std.U8 64#usize) (p1 : profile.Profile) (i1 : Std.Usize)
  (signers : alloc.vec.Vec Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (shown : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done shown)
  | some i2 =>
    let v4 ← profile.Profile.keepers_of p1 i1 i2
    let s := alloc.vec.Vec.deref v4
    let b ← core.slice.Slice.contains core.cmp.PartialEqUsize s share.me
    if b
    then
      let s1 := alloc.vec.Vec.deref signers
      let a6 ←
        hand.sealed
          ({
             record :=
               { profile := p, group := g, tie := a, kid := a1, «name» := a2 },
             me := i,
             own := a3,
             s1 := v,
             ring := v1,
             gamma := v2,
             locks := v3,
             bound := a4
           }, layer) s1 { rid := a5, kind := view.COIN, index := i2 }
      let s2 ← lift (Array.to_slice a6)
      let shown1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 shown s2
      ok (cont (iter1, shown1))
    else ok (cont (iter1, shown))

/-- [outside_tables::hand::send]: loop 2:
    Source: 'outside-tables/src/hand.rs' -/
@[rust_loop]
def _root_.outside_tables.hand.send_loop2
  (share : key.Share) (iter : core.ops.range.Range Std.Usize)
  (p : profile.Profile) (g : frazil.key.Group) (a : Array Std.U8 64#usize)
  (a1 : Array Std.U8 64#usize) (a2 : Array Std.U8 64#usize) (i : Std.Usize)
  (a3 : Array Std.U8 32#usize) (v : alloc.vec.Vec Std.U32)
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U64)) (v2 : alloc.vec.Vec Std.U64)
  (v3 : alloc.vec.Vec forms.Both) (a4 : Array Std.U8 64#usize)
  (layer : Slice (Array Std.U8 32#usize)) (a5 : Array Std.U8 64#usize)
  (p1 : profile.Profile) (i1 : Std.Usize) (signers : alloc.vec.Vec Std.Usize)
  (shown : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, shown1) => hand.send_loop2.body share p g a a1 a2 i a3 v v1 v2
      v3 a4 layer a5 p1 i1 signers iter1 shown1)
    (iter, shown)

/-- [outside_tables::hand::send]: loop body 3:
    Source: 'outside-tables/src/hand.rs' -/
@[rust_loop_body]
def _root_.outside_tables.hand.send_loop3.body
  (share : key.Share) (layer : Slice (Array Std.U8 32#usize))
  (a : Array Std.U8 64#usize) (without : Std.U64)
  (signers : alloc.vec.Vec Std.Usize) (shown : alloc.vec.Vec Std.U8)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        signers k
    let a1 ← Slice.index_usize layer i
    let s := alloc.vec.Vec.deref shown
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        signers k
    let a2 ← hand.verdict a1 a s (share.me, i1) without
    let s1 ← lift (Array.to_slice a2)
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s1
    ok (cont (iter1, out1))

/-- [outside_tables::hand::send]: loop 3:
    Source: 'outside-tables/src/hand.rs' -/
@[rust_loop]
def _root_.outside_tables.hand.send_loop3
  (share : key.Share) (iter : core.ops.range.Range Std.Usize)
  (layer : Slice (Array Std.U8 32#usize)) (a : Array Std.U8 64#usize)
  (without : Std.U64) (signers : alloc.vec.Vec Std.Usize)
  (out : alloc.vec.Vec Std.U8) (shown : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => hand.send_loop3.body share layer a without signers
      shown iter1 out1)
    (iter, out)

/-- [outside_tables::hand::send]:
    Source: 'outside-tables/src/hand.rs' -/
def _root_.outside_tables.hand.send
  (share : key.Share) (layer : Slice (Array Std.U8 32#usize))
  (made : batch.Made) (fresh : Array Std.U8 48#usize) (without : Std.U64) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let signers ← profile.Profile.numbers share.record.profile made.order.signers
  let i ← hand.sent_bytes share.record.profile made.order share.me
  let i1 ← i + 16#usize
  let out := alloc.vec.Vec.with_capacity Std.U8 i1
  let i2 ← Array.index_usize made.order.counts 0#usize
  let i3 ← Array.index_usize made.order.counts 2#usize
  let i4 ← i2 + i3
  let i5 ← 64#usize * i4
  let shown := alloc.vec.Vec.with_capacity Std.U8 i5
  let i6 ← Array.index_usize made.order.counts 0#usize
  let (out1, shown1) ←
    hand.send_loop0 { start := 0#usize, «end» := i6 } share.record.profile
      share.record.group share.record.tie share.record.kid share.record.name
      share.me share.own share.s1 share.ring share.gamma share.locks
      share.bound layer made.order.counts made.order.short made.order.turn
      made.order.signers made.rid made.digest made.x made.u made.wires
      made.bits fresh without signers out shown
  let i7 ← Array.index_usize made.order.counts 1#usize
  let i8 ← profile.Profile.slots share.record.profile
  let i9 ← i7 / i8
  let out2 ←
    hand.send_loop1 { start := 0#usize, «end» := i9 } share.record.profile
      share.record.group share.record.tie share.record.kid share.record.name
      share.me share.own share.s1 share.ring share.gamma share.locks
      share.bound layer made.order.counts made.order.short made.order.turn
      made.order.signers made.rid made.digest made.x made.u made.wires
      made.bits signers out1
  let i10 ← Array.index_usize made.order.counts 2#usize
  let shown2 ←
    hand.send_loop2 share { start := 0#usize, «end» := i10 }
      share.record.profile share.record.group share.record.tie share.record.kid
      share.record.name share.me share.own share.s1 share.ring share.gamma
      share.locks share.bound layer made.rid share.record.profile
      made.order.turn signers shown1
  let s := alloc.vec.Vec.deref shown2
  ct.open_slice core.marker.CopyU8 s
  let s1 := alloc.vec.Vec.deref shown2
  let out3 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out2 s1
  let i11 := alloc.vec.Vec.len signers
  let out4 ←
    hand.send_loop3 share { start := 0#usize, «end» := i11 } layer made.rid
      without signers out3 shown2
  let s2 := alloc.vec.Vec.deref out4
  ct.open_slice core.marker.CopyU8 s2
  ok out4

/-- [outside_tables::hand::enrol_wires]:
    Source: 'outside-tables/src/hand.rs' -/
def _root_.outside_tables.hand.enrol_wires
  (p : (key.Share × (Slice (Array Std.U8 32#usize))))
  (signers : Slice Std.Usize) (label : streams.Label)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let (share, layer) := p
  let v ← alloc.vec.CloneVec.clone core.clone.CloneU32 share.s1
  let s1 ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) v
  let a ← forms.KEY_WIRES
  let wires ← forms.Both.zeros a
  let (v1, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes)) s1
  let (s, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v1)
  let s2 ← hand.hide (layer, share.me) signers label s
  let v2 := deref_mut_back1 s2
  let s11 := deref_mut_back v2
  let v3 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes)) s11
  let s3 := alloc.vec.Vec.deref v3
  ct.open_slice core.marker.CopyU32 s3
  let v4 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes)) s11
  let s4 := alloc.vec.Vec.deref v4
  let out1 ← seed_engine.wire.put_values out s4 23#usize
  let i := alloc.vec.Vec.len share.gamma
  let (s5, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.U64) wires.p { «end» := i }
  let s6 := alloc.vec.Vec.deref share.gamma
  let s7 ← core.slice.Slice.copy_from_slice core.marker.CopyU64 s5 s6
  let v5 := index_mut_back s7
  let i1 := alloc.vec.Vec.len share.gamma
  let (s8, index_mut_back1) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeFromUsizeSlice
      Std.U64) v5 { start := i1 }
  let b ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice forms.Both)
      share.locks 0#usize
  let s9 := alloc.vec.Vec.deref b.p
  let s10 ← core.slice.Slice.copy_from_slice core.marker.CopyU64 s8 s9
  let b1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice forms.Both)
      share.locks 0#usize
  let k ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice seed_engine.k.K)
      b1.k 0#usize
  let (_, index_mut_back2) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
      seed_engine.k.K) wires.k 0#usize
  let v6 := index_mut_back1 s10
  let v7 := index_mut_back2 k
  hand.row (layer, share.me) signers (label, streams.WIRES)
    { p := v6, k := v7 } out1

/-- [outside_tables::hand::enrol_products]: loop body 0:
    Source: 'outside-tables/src/hand.rs' -/
@[rust_loop_body]
def _root_.outside_tables.hand.enrol_products_loop.body
  (share : key.Share) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (key.Share × (alloc.vec.Vec Std.U64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (share, v))
  | some i =>
    let i1 ← i / 4#usize
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64)
        share.gamma i1
    let b ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice forms.Both)
        share.locks 0#usize
    let i3 ← i % 4#usize
    let i4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) 
        b.p i3
    let i5 ← seed_engine.large.mul i2 i4
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64) v
        i
    let v1 := index_mut_back i5
    ok (cont (iter1, v1))

/-- [outside_tables::hand::enrol_products]: loop 0:
    Source: 'outside-tables/src/hand.rs' -/
@[rust_loop]
def _root_.outside_tables.hand.enrol_products_loop
  (iter : core.ops.range.Range Std.Usize) (share : key.Share)
  (v : alloc.vec.Vec Std.U64) :
  Result (key.Share × (alloc.vec.Vec Std.U64))
  := do
  loop
    (fun (iter1, v1) => hand.enrol_products_loop.body share iter1 v1)
    (iter, v)

/-- [outside_tables::hand::enrol_products]:
    Source: 'outside-tables/src/hand.rs' -/
def _root_.outside_tables.hand.enrol_products
  (p : (key.Share × (Slice (Array Std.U8 32#usize))))
  (signers : Slice Std.Usize) (label : streams.Label)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let (share, layer) := p
  let a ← forms.KEY_PRODUCTS
  let products ← forms.Both.zeros a
  let i := alloc.vec.Vec.len products.p
  let (share1, v) ←
    hand.enrol_products_loop { start := 0#usize, «end» := i } share products.p
  hand.row (layer, share1.me) signers (label, streams.PRODUCTS)
    { products with p := v } out

/-- [outside_tables::hand::enrol]:
    Source: 'outside-tables/src/hand.rs' -/
def _root_.outside_tables.hand.enrol
  (share : key.Share) (layer : Slice (Array Std.U8 32#usize))
  (signers : Std.U64) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let all ← profile.Profile.enrollers share.record.profile signers
  let numbers ← profile.Profile.numbers share.record.profile signers
  let out := alloc.vec.Vec.with_capacity Std.U8 8192#usize
  let i ← profile.Profile.keepers share.record.profile
  let s ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.Usize) all { «end» := i }
  let b ← core.slice.Slice.contains core.cmp.PartialEqUsize s share.me
  let out1 ←
    if b
    then
      let s1 := alloc.vec.Vec.deref numbers
      hand.enrol_wires (share, layer) s1 (streams.Label.Enrol share.record.kid
        signers) out
    else ok out
  let s1 := alloc.vec.Vec.deref all
  let b1 ← core.slice.Slice.contains core.cmp.PartialEqUsize s1 share.me
  let out2 ←
    if b1
    then
      let s2 := alloc.vec.Vec.deref numbers
      hand.enrol_products (share, layer) s2 (streams.Label.Enrol
        share.record.kid signers) out1
    else ok out1
  let s2 := alloc.vec.Vec.deref out2
  ct.open_slice core.marker.CopyU8 s2
  ok out2

end outside_tables
