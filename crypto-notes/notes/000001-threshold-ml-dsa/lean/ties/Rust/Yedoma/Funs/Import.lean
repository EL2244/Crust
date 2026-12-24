-- Written by code/translate.sh from the crate yedoma. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Yedoma.Types
import Rust.Yedoma.Ext
import Rust.Yedoma.Funs.Key
import Rust.Yedoma.Funs.Profile
import Rust.Yedoma.Funs.Sealed
import Rust.Yedoma.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace yedoma

variable [X : Ext]

/-- [yedoma::import::kid]:
    Source: 'yedoma/src/import.rs' -/
def _root_.yedoma.import.kid
  (owner : Array Std.U8 64#usize) (setup : Array Std.U8 64#usize)
  («name» : Slice Std.U8) (group : key.Group) :
  Result (Array Std.U8 64#usize)
  := do
  let b ← key.Group.encode group
  let (s, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
      b { start := 72#usize, «end» := 136#usize }
  let s1 ← core.slice.Slice.fill core.clone.CloneU8 s 0#u8
  let s2 ← lift (Array.to_slice owner)
  let s3 ← lift (Array.to_slice setup)
  let b1 := index_mut_back s1
  let s4 := alloc.vec.Vec.deref b1
  let s5 ← lift (Array.to_slice (Array.make 4#usize [ s2, s3, «name», s4 ]))
  seed_engine.hash.digest (Rust.toStr "yedoma/import") s5

/-- [yedoma::import::listed]: loop body 0:
    Source: 'yedoma/src/import.rs' -/
@[rust_loop_body]
def _root_.yedoma.import.listed_loop.body
  (list : Slice (Array Std.U8 64#usize)) (x : Array Std.U8 64#usize)
  (iter : core.ops.range.Range Std.Usize) (out : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let a ← Slice.index_usize list i
    let b ← core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a x
    ok (cont (iter1, out || b))

/-- [yedoma::import::listed]: loop 0:
    Source: 'yedoma/src/import.rs' -/
@[rust_loop]
def _root_.yedoma.import.listed_loop
  (iter : core.ops.range.Range Std.Usize)
  (list : Slice (Array Std.U8 64#usize)) (x : Array Std.U8 64#usize)
  (out : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, out1) => yedoma.import.listed_loop.body list x iter1 out1)
    (iter, out)

/-- [yedoma::import::listed]:
    Source: 'yedoma/src/import.rs' -/
def _root_.yedoma.import.listed
  (list : Slice (Array Std.U8 64#usize)) (x : Array Std.U8 64#usize) :
  Result Bool
  := do
  let i := Slice.len list
  yedoma.import.listed_loop { start := 0#usize, «end» := i } list x false

/-- [yedoma::import::draw]:
    Source: 'yedoma/src/import.rs' -/
def _root_.yedoma.import.draw
  (s : mldsa.keccak.Stream) («to» : Slice Std.U32) (short : Bool) :
  Result (mldsa.keccak.Stream × (Slice Std.U32))
  := do
  if short
  then seed_engine.fp.residues s «to»
  else seed_engine.hash.residues s «to»

/-- [yedoma::import::horner]: loop body 0:
    Source: 'yedoma/src/import.rs' -/
@[rust_loop_body]
def _root_.yedoma.import.horner_loop.body
  (x : Std.U32) (next : Slice Std.U32) (short : Bool)
  (iter : core.ops.range.Range Std.Usize) (sums : Slice Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U32))
    (Slice Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some i =>
    let i1 ←
      if short
      then
        do
        let i2 ← Slice.index_usize sums i
        let i3 ← seed_engine.fp.mul i2 x
        let i4 ← Slice.index_usize next i
        seed_engine.fp.add i3 i4
      else
        do
        let i2 ← Slice.index_usize sums i
        let i3 ← mldsa.ring.mul i2 x
        let i4 ← Slice.index_usize next i
        mldsa.ring.add i3 i4
    let s ← Slice.update sums i i1
    ok (cont (iter1, s))

/-- [yedoma::import::horner]: loop 0:
    Source: 'yedoma/src/import.rs' -/
@[rust_loop]
def _root_.yedoma.import.horner_loop
  (iter : core.ops.range.Range Std.Usize) (sums : Slice Std.U32) (x : Std.U32)
  (next : Slice Std.U32) (short : Bool) :
  Result (Slice Std.U32)
  := do
  loop
    (fun (iter1, sums1) => yedoma.import.horner_loop.body x next short iter1 sums1)
    (iter, sums)

/-- [yedoma::import::horner]:
    Source: 'yedoma/src/import.rs' -/
@[reducible]
def _root_.yedoma.import.horner
  (sums : Slice Std.U32) (x : Std.U32) (next : Slice Std.U32) (short : Bool) :
  Result (Slice Std.U32)
  := do
  yedoma.import.horner_loop { start := 0#usize, «end» := profile.KEY } sums x next
    short

/-- [yedoma::import::complete]: loop body 0:
    Source: 'yedoma/src/import.rs' -/
@[rust_loop_body]
def _root_.yedoma.import.complete_loop.body
  (parts : mldsa.encode.SecretParts) (iter : core.ops.range.Range Std.Usize)
  (t : Array (Array Std.U32 256#usize) 6#usize) (differs : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U32
    256#usize) 6#usize) × Bool) (Bool × (Array (Array Std.U32 256#usize)
    6#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (differs, t))
  | some i =>
    let (a, index_mut_back) ← Array.index_mut_usize t i
    let a1 ← Array.index_usize parts.s2 i
    let a2 ← mldsa.ring.add_assign a a1
    let t1 := index_mut_back a2
    let a3 ← Array.index_usize t1 i
    let s ← lift (Array.to_slice a3)
    ct.open_slice core.marker.CopyU32 s
    let a4 ← Array.index_usize parts.t0 i
    let s1 ← lift (Array.to_slice a4)
    ct.open_slice core.marker.CopyU32 s1
    let a5 ← Array.index_usize t1 i
    let (_, a6) ← mldsa.round.power2rounds a5
    let a7 ← mldsa.ring.lifted a6
    let a8 ← Array.index_usize parts.t0 i
    let b ← core.array.equality.PartialEqArray.ne core.cmp.PartialEqU32 a7 a8
    ok (cont (iter1, t1, differs || b))

/-- [yedoma::import::complete]: loop 0:
    Source: 'yedoma/src/import.rs' -/
@[rust_loop]
def _root_.yedoma.import.complete_loop
  (iter : core.ops.range.Range Std.Usize) (parts : mldsa.encode.SecretParts)
  (t : Array (Array Std.U32 256#usize) 6#usize) (differs : Bool) :
  Result (Bool × (Array (Array Std.U32 256#usize) 6#usize))
  := do
  loop
    (fun (iter1, t1, differs1) => yedoma.import.complete_loop.body parts iter1 t1
      differs1)
    (iter, t, differs)

/-- [yedoma::import::complete]:
    Source: 'yedoma/src/import.rs' -/
@[reducible]
def _root_.yedoma.import.complete
  (parts : mldsa.encode.SecretParts)
  (t : Array (Array Std.U32 256#usize) 6#usize) :
  Result (Bool × (Array (Array Std.U32 256#usize) 6#usize))
  := do
  yedoma.import.complete_loop { start := 0#usize, «end» := 6#usize } parts t false

/-- [yedoma::import::checked]:
    Source: 'yedoma/src/import.rs' -/
def _root_.yedoma.import.checked
  (profile1 : profile.Profile) (holders : Array Std.U8 64#usize)
  (parts : mldsa.encode.SecretParts) :
  Result (core.result.Result key.Group seed_engine.Abort)
  := do
  let s ← lift (Array.to_slice parts.s1)
  let i ← mldsa.ring.vector_norm s 5#usize
  let s1 ← lift (Array.to_slice parts.s2)
  let i1 ← mldsa.ring.vector_norm s1 6#usize
  let long ← mldsa.ring.larger i i1
  let i2 ← lift (core.num.U32.wrapping_sub 4#u32 long)
  let i3 ← i2 >>> 31#i32
  let b ← ct.open core.core.marker.CopyBool (i3 != 0#u32)
  if b
  then ok (core.result.Result.Err seed_engine.Abort.Malformed)
  else
    let rho ←
      ct.open (Array.Insts.CoreMarkerCopy 32#usize core.marker.CopyU8)
        parts.rho
    let a := Array.repeat 256#usize 0#u32
    let t := Array.repeat 6#usize a
    let m ← mldsa.sample.expand_a mldsa.params.Set.MlDsa65 rho
    let s2 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice (Array Std.U32
        256#usize))) parts.s1 { «end» := 5#usize }
    let (s3, to_slice_mut_back) ← lift (Array.to_slice_mut t)
    let s4 ← mldsa.ring.Matrix.times m s2 s3
    let t1 := to_slice_mut_back s4
    let (differs, t2) ← yedoma.import.complete parts t1
    let a1 := Array.repeat 64#usize 0#u8
    let o ← key.Group.new profile1 holders a1 rho t2
    let r ← core.option.Option.ok_or o seed_engine.Abort.Malformed
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      if differs
      then ok (core.result.Result.Err seed_engine.Abort.Malformed)
      else
        let a2 ←
          ct.open (Array.Insts.CoreMarkerCopy 64#usize core.marker.CopyU8)
            parts.tr
        let b1 ←
          core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 val.tr a2
        if b1
        then ok (core.result.Result.Err seed_engine.Abort.Malformed)
        else ok (core.result.Result.Ok val)
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        key.Group (core.convert.FromSame seed_engine.Abort) residual

/-- [yedoma::import::coefficients]: loop body 0:
    Source: 'yedoma/src/import.rs' -/
@[rust_loop_body]
def _root_.yedoma.import.coefficients_loop.body
  (parts : mldsa.encode.SecretParts) (iter : core.ops.range.Range Std.Usize)
  (values : alloc.vec.Vec Std.U32) (short : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32) × (alloc.vec.Vec Std.U32)) ((alloc.vec.Vec Std.U32) ×
    (alloc.vec.Vec Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (values, short))
  | some i =>
    if i < 1280#usize
    then
      let i1 ← i / 256#usize
      let i2 ← i % 256#usize
      let a ← Array.index_usize parts.s1 i1
      let i3 ← Array.index_usize a i2
      let values1 ← alloc.vec.Vec.push values i3
      let i4 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
          values1 i
      let i5 ← mldsa.ring.add i4 4#u32
      let i6 ← seed_engine.fp.sub i5 4#u32
      let short1 ← alloc.vec.Vec.push short i6
      ok (cont (iter1, values1, short1))
    else
      let i1 ← i / 256#usize
      let i2 ← i1 - 5#usize
      let i3 ← i % 256#usize
      let a ← Array.index_usize parts.s2 i2
      let i4 ← Array.index_usize a i3
      let values1 ← alloc.vec.Vec.push values i4
      let i5 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
          values1 i
      let i6 ← mldsa.ring.add i5 4#u32
      let i7 ← seed_engine.fp.sub i6 4#u32
      let short1 ← alloc.vec.Vec.push short i7
      ok (cont (iter1, values1, short1))

/-- [yedoma::import::coefficients]: loop 0:
    Source: 'yedoma/src/import.rs' -/
@[rust_loop]
def _root_.yedoma.import.coefficients_loop
  (iter : core.ops.range.Range Std.Usize) (parts : mldsa.encode.SecretParts)
  (values : alloc.vec.Vec Std.U32) (short : alloc.vec.Vec Std.U32) :
  Result ((alloc.vec.Vec Std.U32) × (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, values1, short1) => yedoma.import.coefficients_loop.body parts iter1
      values1 short1)
    (iter, values, short)

/-- [yedoma::import::coefficients]:
    Source: 'yedoma/src/import.rs' -/
def _root_.yedoma.import.coefficients
  (parts : mldsa.encode.SecretParts) :
  Result ((alloc.vec.Vec Std.U32) × (alloc.vec.Vec Std.U32))
  := do
  let values := alloc.vec.Vec.with_capacity Std.U32 profile.KEY
  let short := alloc.vec.Vec.with_capacity Std.U32 profile.KEY
  yedoma.import.coefficients_loop { start := 0#usize, «end» := profile.KEY } parts
    values short

/-- [yedoma::import::share]: loop body 1:
    Source: 'yedoma/src/import.rs' -/
@[rust_loop_body]
def _root_.yedoma.import.share_loop0_loop0.body
  (slot : Std.Usize) (short : Bool) (next : alloc.vec.Vec Std.U32)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U32)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U32))) (alloc.vec.Vec (alloc.vec.Vec Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let (v, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec Std.U32)) out j
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut v)
    let i ← j + 1#usize
    let i1 ← i + slot
    let i2 ← lift (UScalar.cast .U32 i1)
    let s1 := alloc.vec.Vec.deref next
    let s2 ← yedoma.import.horner s i2 s1 short
    let v1 := deref_mut_back s2
    let out1 := index_mut_back v1
    ok (cont (iter1, out1))

/-- [yedoma::import::share]: loop 1:
    Source: 'yedoma/src/import.rs' -/
@[rust_loop]
def _root_.yedoma.import.share_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (slot : Std.Usize) (short : Bool)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U32)) (next : alloc.vec.Vec Std.U32)
  :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, out1) => yedoma.import.share_loop0_loop0.body slot short next iter1
      out1)
    (iter, out)

/-- [yedoma::import::share]: loop body 0:
    Source: 'yedoma/src/import.rs' -/
@[rust_loop_body]
def _root_.yedoma.import.share_loop0.body
  (values : Slice Std.U32) (i : Std.Usize) (i1 : Std.Usize) (slot : Std.Usize)
  (short : Bool) (iter : core.ops.range.Range Std.Usize)
  (s : mldsa.keccak.Stream) (out : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (next : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × mldsa.keccak.Stream ×
    (alloc.vec.Vec (alloc.vec.Vec Std.U32)) × (alloc.vec.Vec Std.U32))
    (mldsa.keccak.Stream × (alloc.vec.Vec (alloc.vec.Vec Std.U32)) ×
    (alloc.vec.Vec Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (s, out, next))
  | some d =>
    let (s1, next1) ←
      if d = i1
      then
        do
        let (s2, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut next)
        let s3 ← core.slice.Slice.copy_from_slice core.marker.CopyU32 s2 values
        let next2 := deref_mut_back s3
        ok (s, next2)
      else
        do
        let (s2, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut next)
        let (s3, s4) ← yedoma.import.draw s s2 short
        let next2 := deref_mut_back s4
        ok (s3, next2)
    let out1 ←
      yedoma.import.share_loop0_loop0 { start := 0#usize, «end» := i } slot short out
        next1
    ok (cont (iter1, s1, out1, next1))

/-- [yedoma::import::share]: loop 0:
    Source: 'yedoma/src/import.rs' -/
@[rust_loop]
def _root_.yedoma.import.share_loop0
  (iter : core.ops.range.Range Std.Usize) (values : Slice Std.U32)
  (i : Std.Usize) (i1 : Std.Usize) (slot : Std.Usize) (short : Bool)
  (s : mldsa.keccak.Stream) (out : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (next : alloc.vec.Vec Std.U32) :
  Result (mldsa.keccak.Stream × (alloc.vec.Vec (alloc.vec.Vec Std.U32)) ×
    (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, s1, out1, next1) => yedoma.import.share_loop0.body values i i1 slot
      short iter1 s1 out1 next1)
    (iter, s, out, next)

/-- [yedoma::import::share]:
    Source: 'yedoma/src/import.rs' -/
def _root_.yedoma.import.share
  (values : Slice Std.U32) (p : profile.Profile) (slot : Std.Usize)
  (short : Bool) (s : mldsa.keccak.Stream) :
  Result ((alloc.vec.Vec (alloc.vec.Vec Std.U32)) × mldsa.keccak.Stream)
  := do
  let v ← alloc.vec.from_elem core.clone.CloneU32 0#u32 profile.KEY
  let out ←
    alloc.vec.from_elem (core.clone.CloneallocvecVec core.clone.CloneU32) v p.n
  let next ← alloc.vec.from_elem core.clone.CloneU32 0#u32 profile.KEY
  let i ← p.f + 1#usize
  let (s1, out1, next1) ←
    yedoma.import.share_loop0 { start := 0#usize, «end» := i } values p.n p.f slot
      short s out next
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes) next1
  ok (out1, s1)

/-- [yedoma::import::vectors]: loop body 0:
    Source: 'yedoma/src/import.rs' -/
@[rust_loop_body]
def _root_.yedoma.import.vectors_loop.body
  (short : Slice Std.U32) (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (i3 : Std.Usize) (i4 : Std.Usize) (i5 : Std.Usize) (b : Bool) (b1 : Bool)
  (b2 : Bool) (s : sealed.Seals) (iter : core.ops.range.Range Std.Usize)
  (s1 : mldsa.keccak.Stream)
  (out : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.U32))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × mldsa.keccak.Stream ×
    (alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.U32)))) ((alloc.vec.Vec
    (alloc.vec.Vec (alloc.vec.Vec Std.U32))) × mldsa.keccak.Stream))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, s1))
  | some slot =>
    let (v, s2) ←
      yedoma.import.share short
        {
          n := i,
          f := i1,
          m := i2,
          t := i3,
          approvers := i4,
          slots := i5,
          fixed := b,
          flat := b1,
          approval := b2,
          seals := s
        } slot true s1
    let out1 ← alloc.vec.Vec.push out v
    ok (cont (iter1, s2, out1))

/-- [yedoma::import::vectors]: loop 0:
    Source: 'yedoma/src/import.rs' -/
@[rust_loop]
def _root_.yedoma.import.vectors_loop
  (iter : core.ops.range.Range Std.Usize) (short : Slice Std.U32)
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (i4 : Std.Usize) (i5 : Std.Usize) (b : Bool) (b1 : Bool) (b2 : Bool)
  (s : sealed.Seals) (s1 : mldsa.keccak.Stream)
  (out : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.U32))) :
  Result ((alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.U32))) ×
    mldsa.keccak.Stream)
  := do
  loop
    (fun (iter1, s2, out1) => yedoma.import.vectors_loop.body short i i1 i2 i3 i4 i5 b
      b1 b2 s iter1 s2 out1)
    (iter, s1, out)

/-- [yedoma::import::vectors]:
    Source: 'yedoma/src/import.rs' -/
def _root_.yedoma.import.vectors
  (values : Slice Std.U32) (short : Slice Std.U32) (p : profile.Profile)
  (s : mldsa.keccak.Stream) :
  Result ((alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.U32))) ×
    mldsa.keccak.Stream)
  := do
  let i ← 1#usize + p.slots
  let out :=
    alloc.vec.Vec.with_capacity (alloc.vec.Vec (alloc.vec.Vec Std.U32)) i
  let (v, s1) ← yedoma.import.share values p 0#usize false s
  let out1 ← alloc.vec.Vec.push out v
  yedoma.import.vectors_loop { start := 0#usize, «end» := p.slots } short p.n 
    p.f p.m p.t p.approvers p.slots p.fixed p.flat p.approval p.seals s1 out1

/-- [yedoma::import::string]: loop body 0:
    Source: 'yedoma/src/import.rs' -/
@[rust_loop_body]
def _root_.yedoma.import.string_loop.body
  (points : Slice (alloc.vec.Vec (alloc.vec.Vec Std.U32))) (j : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (b : zeroize.Zeroizing (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec Std.U8))) (zeroize.Zeroizing (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done b)
  | some i =>
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) b
    let v1 ← Slice.index_usize points i
    let v2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U32)) v1 j
    let s := alloc.vec.Vec.deref v2
    if i = 0#usize
    then
      let v3 ← seed_engine.wire.put_values v s 23#usize
      let b1 := deref_mut_back v3
      ok (cont (iter1, b1))
    else
      let v3 ← seed_engine.wire.put_values v s 10#usize
      let b1 := deref_mut_back v3
      ok (cont (iter1, b1))

/-- [yedoma::import::string]: loop 0:
    Source: 'yedoma/src/import.rs' -/
@[rust_loop]
def _root_.yedoma.import.string_loop
  (iter : core.ops.range.Range Std.Usize)
  (points : Slice (alloc.vec.Vec (alloc.vec.Vec Std.U32))) (j : Std.Usize)
  (b : zeroize.Zeroizing (alloc.vec.Vec Std.U8)) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, b1) => yedoma.import.string_loop.body points j iter1 b1)
    (iter, b)

/-- [yedoma::import::string]:
    Source: 'yedoma/src/import.rs' -/
def _root_.yedoma.import.string
  (group : key.Group) («name» : Array Std.U8 64#usize)
  (points : Slice (alloc.vec.Vec (alloc.vec.Vec Std.U32))) (j : Std.Usize) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  := do
  let i ← key.GROUP_BYTES
  let i1 ← i + 129#usize
  let i2 ← key.vector_bytes group.profile
  let i3 ← i1 + i2
  let v := alloc.vec.Vec.with_capacity Std.U8 i3
  let b ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v
  let (v1, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) b
  let v2 ← key.Group.encode group
  let s := alloc.vec.Vec.deref v2
  let v3 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v1 s
  let b1 := deref_mut_back v3
  let (v4, deref_mut_back1) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) b1
  let i4 ← lift (UScalar.cast .U8 j)
  let v5 ← alloc.vec.Vec.push v4 i4
  let b2 := deref_mut_back1 v5
  let (v6, deref_mut_back2) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) b2
  let s1 ← lift (Array.to_slice «name»)
  let v7 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v6 s1
  let i5 := Slice.len points
  let b3 := deref_mut_back2 v7
  let b4 ← yedoma.import.string_loop { start := 0#usize, «end» := i5 } points j b3
  let (v8, deref_mut_back3) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) b4
  let v9 ← seed_engine.hash.end (Rust.toStr "yedoma/string") v8
  ok (deref_mut_back3 v9)

/-- [yedoma::import::split]: loop body 0:
    Source: 'yedoma/src/import.rs' -/
@[rust_loop_body]
def _root_.yedoma.import.split_loop.body
  (p : profile.Profile) (a : Array Std.U8 64#usize)
  (a1 : Array Std.U8 64#usize) (v : alloc.vec.Vec Std.U8)
  (a2 : Array Std.U8 64#usize) (m : mldsa.ring.Matrix)
  (a3 : Array (Array Std.U32 256#usize) 6#usize)
  («name» : Array Std.U8 64#usize)
  (points : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.U32)))
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec Std.U8))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (zeroize.Zeroizing (alloc.vec.Vec Std.U8)))) (alloc.vec.Vec
    (zeroize.Zeroizing (alloc.vec.Vec Std.U8))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let s := alloc.vec.Vec.deref points
    let z ←
      yedoma.import.string
        {
          profile := p,
          holders := a,
          kid := a1,
          pk := v,
          tr := a2,
          a := m,
          t := a3
        } «name» s j
    let out1 ← alloc.vec.Vec.push out z
    ok (cont (iter1, out1))

/-- [yedoma::import::split]: loop 0:
    Source: 'yedoma/src/import.rs' -/
@[rust_loop]
def _root_.yedoma.import.split_loop
  (iter : core.ops.range.Range Std.Usize) (p : profile.Profile)
  (a : Array Std.U8 64#usize) (a1 : Array Std.U8 64#usize)
  (v : alloc.vec.Vec Std.U8) (a2 : Array Std.U8 64#usize)
  (m : mldsa.ring.Matrix) (a3 : Array (Array Std.U32 256#usize) 6#usize)
  («name» : Array Std.U8 64#usize)
  (points : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.U32)))
  (out : alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec Std.U8))) :
  Result (alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec Std.U8)))
  := do
  loop
    (fun (iter1, out1) => yedoma.import.split_loop.body p a a1 v a2 m a3 «name» points
      iter1 out1)
    (iter, out)

/-- [yedoma::import::split]:
    Source: 'yedoma/src/import.rs' -/
def _root_.yedoma.import.split
  (profile1 : profile.Profile) (terms : seed_engine.keys.Terms)
  (t : ((Slice (alloc.vec.Vec Std.U8)) × (Slice Std.U8) × (Array Std.U8
  64#usize))) (kept : Slice Std.U8) (fresh : Array Std.U8 64#usize) :
  Result (core.result.Result (alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec
    Std.U8))) seed_engine.Abort)
  := do
  let (kems, owner, setup) := t
  let b ← profile.Profile.valid profile1
  if b
  then
    let b1 ← profile.Profile.fits profile1 terms
    if b1
    then
      let b2 ← key.lists terms kems
      if b2
      then
        let o ← seed_engine.hash.whole (Rust.toStr "yedoma/kept") kept
        match o with
        | none => ok (core.result.Result.Err seed_engine.Abort.Malformed)
        | some len =>
          let sk ←
            core.slice.index.Slice.index
              (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) kept
              { «end» := len }
          let i := Slice.len sk
          let i1 ← mldsa.params.Set.sk_len mldsa.params.Set.MlDsa65
          if i != i1
          then ok (core.result.Result.Err seed_engine.Abort.Malformed)
          else
            let parts ← mldsa.encode.sk_decode mldsa.params.Set.MlDsa65 sk
            let r ← yedoma.import.checked profile1 terms.holders parts
            let cf ← core.result.Result.Insts.CoreOpsTry.branch r
            match cf with
            | core.ops.control_flow.ControlFlow.Continue val =>
              let owner1 ← key.named owner
              let s ← lift (Array.to_slice fresh)
              let s1 ← lift (Array.to_slice owner1)
              let s2 ← lift (Array.to_slice setup)
              let v ← key.Group.encode val
              let s3 := alloc.vec.Vec.deref v
              let s4 ←
                lift (Array.to_slice
                  (Array.make 5#usize [ s, s1, s2, s3, sk ]))
              let s5 ← seed_engine.hash.oracle (Rust.toStr "yedoma/split") s4
              let «name» := Array.repeat 64#usize 0#u8
              let (s6, to_slice_mut_back) ← lift (Array.to_slice_mut «name»)
              let (s7, s8) ← mldsa.keccak.Stream.squeeze s5 s6
              let name1 := to_slice_mut_back s8
              let a ←
                ct.open (Array.Insts.CoreMarkerCopy 64#usize
                  core.marker.CopyU8) name1
              let s9 ← lift (Array.to_slice a)
              let a1 ← yedoma.import.kid owner1 setup s9 val
              let (values, short) ← yedoma.import.coefficients parts
              let s10 := alloc.vec.Vec.deref values
              let s11 := alloc.vec.Vec.deref short
              let (points, _) ← yedoma.import.vectors s10 s11 profile1 s7
              let out :=
                alloc.vec.Vec.with_capacity (zeroize.Zeroizing (alloc.vec.Vec
                  Std.U8)) profile1.n
              let out1 ←
                yedoma.import.split_loop { start := 0#usize, «end» := profile1.n }
                  val.profile val.holders a1 val.pk val.tr val.a val.t name1
                  points out
              let _ ←
                alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize
                  (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)
                  values
              let _ ←
                alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize
                  (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)
                  short
              let _ ←
                alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize
                  (alloc.vec.Vec.Insts.ZeroizeZeroize
                  (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
                  U32.Insts.ZeroizeDefaultIsZeroes))) points
              ok (core.result.Result.Ok out1)
            | core.ops.control_flow.ControlFlow.Break residual =>
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                (alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec Std.U8)))
                (core.convert.FromSame seed_engine.Abort) residual
      else ok (core.result.Result.Err seed_engine.Abort.Order)
    else ok (core.result.Result.Err seed_engine.Abort.Order)
  else ok (core.result.Result.Err seed_engine.Abort.Order)

/-- [yedoma::import::take]:
    Source: 'yedoma/src/import.rs' -/
def _root_.yedoma.import.take
  (profile1 : profile.Profile)
  (p : ((Slice Std.U8) × (Slice (Array Std.U8 64#usize))))
  (t : (seed_engine.keys.Keys × (Option (Slice Std.U8)) × (Slice (alloc.vec.Vec
  Std.U8)))) (pk : Slice Std.U8) (dealt : Slice Std.U8) :
  Result (core.result.Result key.Share seed_engine.Abort)
  := do
  let (owner, stored) := p
  let (keys, dealer, kems) := t
  let o ← seed_engine.hash.whole (Rust.toStr "yedoma/string") dealt
  match o with
  | none => ok (core.result.Result.Err seed_engine.Abort.Malformed)
  | some len =>
    let dealt1 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) dealt
        { «end» := len }
    let i ← key.GROUP_BYTES
    let i1 ← i + 65#usize
    if len < i1
    then ok (core.result.Result.Err seed_engine.Abort.Malformed)
    else
      let i2 ← key.GROUP_BYTES
      let i3 ← i2 + 65#usize
      let s ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) dealt1
          { «end» := i3 }
      ct.open_slice core.marker.CopyU8 s
      let i4 ← key.GROUP_BYTES
      let s1 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) dealt1
          { «end» := i4 }
      let r ← key.Group.decode s1
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let i5 ← key.GROUP_BYTES
        let i6 ← i5 + 1#usize
        let i7 ← key.GROUP_BYTES
        let i8 ← i7 + 65#usize
        let «name» ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) dealt1
            { start := i6, «end» := i8 }
        let b ←
          profile.Profile.Insts.CoreCmpPartialEqProfile.eq val.profile profile1
        let b1 ←
          core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8
            val.holders keys.terms.holders
        let b2 ←
          alloc.vec.Vec.Insts.CoreCmpPartialEqShared0Slice.eq Global
            core.cmp.PartialEqU8 val.pk pk
        let b3 ← profile.Profile.fits profile1 keys.terms
        let i9 ← key.GROUP_BYTES
        let i10 ← Slice.index_usize dealt1 i9
        let i11 ← lift (UScalar.cast .Usize i10)
        let b4 ← key.recorded keys dealer kems
        let s2 ← seed_engine.keys.Keys.family keys
        let b5 ← core.slice.Slice.is_empty s2
        let b6 ← sealed.Profile.sealed profile1
        let b7 ← seed_engine.sealed.Keys.sealed keys
        let owner1 ← key.named owner
        let a ← yedoma.import.kid owner1 keys.name «name» val
        let b8 ←
          core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 val.kid a
        if ((¬ ((b && b1) && b2)) || (¬ ((((b3 && (i11 = keys.me)) && b4) &&
          b5) && (b6 = b7)))) || b8
        then ok (core.result.Result.Err seed_engine.Abort.Order)
        else
          let b9 ← yedoma.import.listed stored val.kid
          if b9
          then ok (core.result.Result.Err seed_engine.Abort.Used)
          else
            let i12 ← key.GROUP_BYTES
            let i13 ← i12 + 65#usize
            let s3 ←
              core.slice.index.Slice.index
                (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) dealt1
                { start := i13 }
            let r1 ← key.Share.of_vectors val keys.me s3
            let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
            match cf1 with
            | core.ops.control_flow.ControlFlow.Continue val1 =>
              let z ← seed_engine.keys.Keys.digest keys
              let a1 ←
                zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                  (Array.Insts.ZeroizeZeroize 64#usize (zeroize.Zeroize.Blanket
                  U8.Insts.ZeroizeDefaultIsZeroes)) z
              let s4 ←
                core.array.Array.index (core.ops.index.IndexSlice
                  (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a1 ()
              let val2 ←
                key.Share.bind val1 (seed_engine.keys.Origin.Dealt owner1) s4
              ok (core.result.Result.Ok val2)
            | core.ops.control_flow.ControlFlow.Break residual =>
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                key.Share (core.convert.FromSame seed_engine.Abort) residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          key.Share (core.convert.FromSame seed_engine.Abort) residual

end yedoma
