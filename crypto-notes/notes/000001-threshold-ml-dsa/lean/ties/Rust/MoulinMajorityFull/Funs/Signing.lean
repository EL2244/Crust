-- Written by code/translate.sh from the crate moulin-majority-full. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.MoulinMajorityFull.Funs.AllocSrcAlloc
import Rust.MoulinMajorityFull.Funs.AllocSrcSync
import Rust.MoulinMajorityFull.Funs.Field
import Rust.MoulinMajorityFull.Funs.Fips
import Rust.MoulinMajorityFull.Funs.Lib
import Rust.MoulinMajorityFull.Funs.Lift
import Rust.MoulinMajorityFull.Funs.Link
import Rust.MoulinMajorityFull.Funs.Open
import Rust.MoulinMajorityFull.Funs.Pick
import Rust.MoulinMajorityFull.Funs.Rounds
import Rust.MoulinMajorityFull.Funs.Secret
import Rust.MoulinMajorityFull.Funs.Statistic
import Rust.MoulinMajorityFull.Funs.Task
import Rust.MoulinMajorityFull.Funs.Wire
import Rust.MoulinMajorityFull.Models.Guard
import Rust.MoulinMajorityFull.Models.Types
import Rust.MoulinMajorityFull.Types.Field
import Rust.MoulinMajorityFull.Types.Fips
import Rust.MoulinMajorityFull.Types.Lib
import Rust.MoulinMajorityFull.Types.Link
import Rust.MoulinMajorityFull.Types.Open
import Rust.MoulinMajorityFull.Types.Params
import Rust.MoulinMajorityFull.Types.Pick
import Rust.MoulinMajorityFull.Types.Secret
import Rust.MoulinMajorityFull.Types.Signing
import Rust.MoulinMajorityFull.Types.Wire
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_majority_full

variable [X : MoulinMajority.Rust.Ext]

/-- [moulin_majority_full::signing::add_into]: loop body 0:
    Source: 'moulin/majority-full/src/signing.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.signing.add_into_loop.body
  (x : Slice field.Fq) (iter : core.ops.range.Range Std.Usize)
  (w : Slice field.Fq) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice field.Fq))
    (Slice field.Fq))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done w)
  | some k =>
    let f ← Slice.index_usize w k
    let f1 ← Slice.index_usize x k
    let f2 ← field.Fq.Insts.CoreOpsArithAddFqFq.add f f1
    let s ← Slice.update w k f2
    ok (cont (iter1, s))

/-- [moulin_majority_full::signing::add_into]: loop 0:
    Source: 'moulin/majority-full/src/signing.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.signing.add_into_loop
  (iter : core.ops.range.Range Std.Usize) (w : Slice field.Fq)
  (x : Slice field.Fq) :
  Result (Slice field.Fq)
  := do
  loop
    (fun (iter1, w1) => signing.add_into_loop.body x iter1 w1)
    (iter, w)

/-- [moulin_majority_full::signing::add_into]:
    Source: 'moulin/majority-full/src/signing.rs' -/
def _root_.moulin_majority_full.signing.add_into
  (w : Slice field.Fq) (x : Slice field.Fq) : Result (Slice field.Fq) := do
  let i := Slice.len w
  let i1 := Slice.len x
  let count ← if i < i1
              then ok (Slice.len w)
              else ok (Slice.len x)
  signing.add_into_loop { start := 0#usize, «end» := count } w x

/-- [moulin_majority_full::signing::image]:
    Source: 'moulin/majority-full/src/signing.rs' -/
def _root_.moulin_majority_full.signing.image
  (key1 : fips.PublicKey) (x : Slice field.Fq) :
  Result (secret.Secret (alloc.vec.Vec field.Fq))
  := do
  let m ← fips.PublicKey.impl.matrix key1
  let i ← fips.LEN_L
  let s ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      field.Fq) x { «end» := i }
  let w ← fips.Matrix.times m s
  let (v, deref_mut_back) ←
    secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      field.Fq.Insts.ZeroizeDefaultIsZeroes) w
  let (s1, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v)
  let i1 ← fips.LEN_L
  let s2 ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice field.Fq) x
      { start := i1 }
  let s3 ← signing.add_into s1 s2
  let v1 := deref_mut_back1 s3
  ok (deref_mut_back v1)

/-- [moulin_majority_full::signing::{moulin_majority_full::signing::Attempts}::new]:
    Source: 'moulin/majority-full/src/signing.rs' -/
def _root_.moulin_majority_full.signing.Attempts.new
  (entered : signing.Entered)
  (attempts : alloc.vec.Vec (Option signing.Attempt)) :
  Result signing.Attempts
  := do
  let a ← alloc.sync.Arc.new entered
  ok { entered := a, attempts }

/-- [moulin_majority_full::signing::centred]:
    Source: 'moulin/majority-full/src/signing.rs' -/
def _root_.moulin_majority_full.signing.centred (z : field.Fq) : Result Std.I64 := do
  let i ← field.Fq.value z
  let i1 ← lift (UScalar.hcast .I64 i)
  let i2 ← field.Fq.value z
  let i3 ← field.Q / 2#u32
  let i4 ← if i2 > i3
           then ok (UScalar.hcast .I64 field.Q)
           else ok 0#i64
  i1 - i4

/-- [moulin_majority_full::signing::signature]: loop body 0:
    Source: 'moulin/majority-full/src/signing.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.signing.signature_loop0.body
  («public» : Slice field.Fq) (opened : Slice field.Fq)
  (offset : alloc.vec.Vec Std.I64) (iter : core.ops.range.Range Std.Usize)
  (z : alloc.vec.Vec Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.I64)) (alloc.vec.Vec Std.I64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done z)
  | some i =>
    let f ← Slice.index_usize opened i
    let f1 ← Slice.index_usize «public» i
    let f2 ← field.Fq.Insts.CoreOpsArithAddFqFq.add f f1
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64)
        offset i
    let f3 ← field.Fq.from_i64 i1
    let f4 ← field.Fq.Insts.CoreOpsArithAddFqFq.add f2 f3
    let i2 ← signing.centred f4
    let z1 ← alloc.vec.Vec.push z i2
    ok (cont (iter1, z1))

/-- [moulin_majority_full::signing::signature]: loop 0:
    Source: 'moulin/majority-full/src/signing.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.signing.signature_loop0
  (iter : core.ops.range.Range Std.Usize) («public» : Slice field.Fq)
  (opened : Slice field.Fq) (offset : alloc.vec.Vec Std.I64)
  (z : alloc.vec.Vec Std.I64) :
  Result (alloc.vec.Vec Std.I64)
  := do
  loop
    (fun (iter1, z1) => signing.signature_loop0.body «public» opened offset
      iter1 z1)
    (iter, z)

/-- [moulin_majority_full::signing::signature]: loop body 1:
    Source: 'moulin/majority-full/src/signing.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.signing.signature_loop1.body
  (v : alloc.vec.Vec Std.U8) (iter : core.ops.range.Range Std.Usize)
  (w1 : alloc.vec.Vec Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.I64)) (alloc.vec.Vec Std.I64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done w1)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) v i
    let i2 ← lift (UScalar.hcast .I64 i1)
    let w11 ← alloc.vec.Vec.push w1 i2
    ok (cont (iter1, w11))

/-- [moulin_majority_full::signing::signature]: loop 1:
    Source: 'moulin/majority-full/src/signing.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.signing.signature_loop1
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U8)
  (w1 : alloc.vec.Vec Std.I64) :
  Result (alloc.vec.Vec Std.I64)
  := do
  loop
    (fun (iter1, w11) => signing.signature_loop1.body v iter1 w11)
    (iter, w1)

/-- [moulin_majority_full::signing::signature]:
    Source: 'moulin/majority-full/src/signing.rs' -/
def _root_.moulin_majority_full.signing.signature
  (key1 : fips.PublicKey) (mu : Array Std.U8 64#usize) (pick1 : pick.Pick)
  («public» : Slice field.Fq) (opened : Slice field.Fq) :
  Result (Option (alloc.vec.Vec Std.U8))
  := do
  let offset ← pick.Pick.impl.offset pick1
  let i := Slice.len opened
  let i1 := Slice.len «public»
  let count ← if i < i1
              then ok (Slice.len opened)
              else ok (Slice.len «public»)
  let i2 := alloc.vec.Vec.len offset
  let count1 ← if count < i2
               then ok count
               else ok (alloc.vec.Vec.len offset)
  let z := alloc.vec.Vec.with_capacity Std.I64 count1
  let z1 ←
    signing.signature_loop0 { start := 0#usize, «end» := count1 } «public»
      opened offset z
  let i3 := alloc.vec.Vec.len pick1.w1
  let w1 := alloc.vec.Vec.with_capacity Std.I64 i3
  let i4 := alloc.vec.Vec.len pick1.w1
  let w11 ←
    signing.signature_loop1 { start := 0#usize, «end» := i4 } pick1.w1 w1
  let s := alloc.vec.Vec.deref z1
  let s1 := alloc.vec.Vec.deref w11
  fips.PublicKey.signature key1 mu pick1.ctilde s s1

/-- [moulin_majority_full::signing::last]:
    Source: 'moulin/majority-full/src/signing.rs' -/
def _root_.moulin_majority_full.signing.last (attempts : Std.Usize) : Result wire.Field := do
  let i ← fips.LEN_L
  let i1 ← i * attempts
  let v ← wire.Vector.values_q i1
  wire.Field.new wire.Route.Told (Array.make 1#usize [ v ])

/-- [moulin_majority_full::signing::accepts]:
    Source: 'moulin/majority-full/src/signing.rs' -/
def _root_.moulin_majority_full.signing.accepts (acc : field.Fp) : Result Bool := do
  field.Fp.Insts.CoreCmpPartialEqFp.eq acc field.Fp.ONE

/-- [moulin_majority_full::signing::acc]: loop body 0:
    Source: 'moulin/majority-full/src/signing.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.signing.acc_loop.body
  (admitted : Array Bool 120#usize) (hot : Slice field.Fp)
  (iter : core.ops.range.Range Std.Usize) (sum : field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × field.Fp) field.Fp)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some j =>
    let b ← Array.index_usize admitted j
    if b
    then
      let f ← Slice.index_usize hot j
      let sum1 ← field.Fp.Insts.CoreOpsArithAddFpFp.add sum f
      ok (cont (iter1, sum1))
    else ok (cont (iter1, sum))

/-- [moulin_majority_full::signing::acc]: loop 0:
    Source: 'moulin/majority-full/src/signing.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.signing.acc_loop
  (iter : core.ops.range.Range Std.Usize) (admitted : Array Bool 120#usize)
  (hot : Slice field.Fp) (sum : field.Fp) :
  Result field.Fp
  := do
  loop
    (fun (iter1, sum1) => signing.acc_loop.body admitted hot iter1 sum1)
    (iter, sum)

/-- [moulin_majority_full::signing::acc]:
    Source: 'moulin/majority-full/src/signing.rs' -/
def _root_.moulin_majority_full.signing.acc
  (params1 : params.Params) (gv : field.Fp) (own : signing.Attempt) :
  Result field.Fp
  := do
  let admitted ← statistic.admitted params1 gv
  let v ←
    secret.Secret.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      field.Fp.Insts.ZeroizeDefaultIsZeroes) own.coin
  let hot ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
      field.Fp) v { start := 1#usize }
  let i := Slice.len hot
  let s ← lift (Array.to_slice admitted)
  let i1 := Slice.len s
  let count ←
    if i < i1
    then ok (Slice.len hot)
    else do
         let s1 ← lift (Array.to_slice admitted)
         ok (Slice.len s1)
  signing.acc_loop { start := 0#usize, «end» := count } admitted hot
    field.Fp.ZERO

/-- [moulin_majority_full::signing::acc_points]: loop body 0:
    Source: 'moulin/majority-full/src/signing.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.signing.acc_points_loop.body
  (entered : signing.Entered)
  (live : Slice (Option (pick.Pick × signing.Attempt))) (gv : Slice field.Fp)
  (iter : core.ops.range.Range Std.Usize)
  (points : secret.Secret (alloc.vec.Vec field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (secret.Secret
    (alloc.vec.Vec field.Fp))) (secret.Secret (alloc.vec.Vec field.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done points)
  | some i =>
    let o1 ← Slice.index_usize live i
    match o1 with
    | none => ok (cont (iter1, points))
    | some p =>
      let (_, own) := p
      let f ← Slice.index_usize gv i
      let f1 ← signing.acc entered.params f own
      let points1 ←
        secret.SecretVec.push field.Fp.Insts.ZeroizeDefaultIsZeroes points f1
      ok (cont (iter1, points1))

/-- [moulin_majority_full::signing::acc_points]: loop 0:
    Source: 'moulin/majority-full/src/signing.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.signing.acc_points_loop
  (iter : core.ops.range.Range Std.Usize) (entered : signing.Entered)
  (live : Slice (Option (pick.Pick × signing.Attempt))) (gv : Slice field.Fp)
  (points : secret.Secret (alloc.vec.Vec field.Fp)) :
  Result (secret.Secret (alloc.vec.Vec field.Fp))
  := do
  loop
    (fun (iter1, points1) => signing.acc_points_loop.body entered live gv iter1
      points1)
    (iter, points)

/-- [moulin_majority_full::signing::acc_points]:
    Source: 'moulin/majority-full/src/signing.rs' -/
def _root_.moulin_majority_full.signing.acc_points
  (entered : signing.Entered)
  (live : Slice (Option (pick.Pick × signing.Attempt))) (gv : Slice field.Fp)
  (participant1 : Bool) :
  Result (secret.Secret (alloc.vec.Vec field.Fp))
  := do
  let i := Slice.len live
  let i1 := Slice.len gv
  let count ← if i < i1
              then ok (Slice.len live)
              else ok (Slice.len gv)
  let v := alloc.vec.Vec.with_capacity field.Fp count
  let points ←
    secret.Secret.new (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      field.Fp.Insts.ZeroizeDefaultIsZeroes) v
  if participant1
  then
    signing.acc_points_loop { start := 0#usize, «end» := count } entered live
      gv points
  else ok points

/-- [moulin_majority_full::signing::challenges]: loop body 1:
    Source: 'moulin/majority-full/src/signing.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.signing.challenges_loop0_loop0.body
  (a : Array Std.I64 256#usize) (iter : core.ops.range.Range Std.Usize)
  (bytes : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done bytes)
  | some k =>
    let i ← Array.index_usize a k
    let i1 ← i % 3#i64
    let i2 ← i1 + 3#i64
    let i3 ← lift (IScalar.hcast .U8 i2)
    let i4 ← i3 % 3#u8
    let bytes1 ← alloc.vec.Vec.push bytes i4
    ok (cont (iter1, bytes1))

/-- [moulin_majority_full::signing::challenges]: loop 1:
    Source: 'moulin/majority-full/src/signing.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.signing.challenges_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (bytes : alloc.vec.Vec Std.U8)
  (a : Array Std.I64 256#usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, bytes1) => signing.challenges_loop0_loop0.body a iter1 bytes1)
    (iter, bytes)

/-- [moulin_majority_full::signing::challenges]: loop body 0:
    Source: 'moulin/majority-full/src/signing.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.signing.challenges_loop0.body
  (live : Slice (Option (pick.Pick × signing.Attempt)))
  (iter : core.ops.range.Range Std.Usize) (bytes : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done bytes)
  | some i =>
    let o1 ← Slice.index_usize live i
    match o1 with
    | none => ok (cont (iter1, bytes))
    | some p =>
      let (pick1, _) := p
      let s ← lift (Array.to_slice pick1.c)
      let i1 := Slice.len s
      let bytes1 ←
        signing.challenges_loop0_loop0 { start := 0#usize, «end» := i1 } bytes
          pick1.c
      ok (cont (iter1, bytes1))

/-- [moulin_majority_full::signing::challenges]: loop 0:
    Source: 'moulin/majority-full/src/signing.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.signing.challenges_loop0
  (iter : core.ops.range.Range Std.Usize)
  (live : Slice (Option (pick.Pick × signing.Attempt)))
  (bytes : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, bytes1) => signing.challenges_loop0.body live iter1 bytes1)
    (iter, bytes)

/-- [moulin_majority_full::signing::challenges]:
    Source: 'moulin/majority-full/src/signing.rs' -/
def _root_.moulin_majority_full.signing.challenges
  (live : Slice (Option (pick.Pick × signing.Attempt))) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := Slice.len live
  let i1 ← 256#usize * i
  let bytes := alloc.vec.Vec.with_capacity Std.U8 i1
  let i2 := Slice.len live
  signing.challenges_loop0 { start := 0#usize, «end» := i2 } live bytes

/-- [moulin_majority_full::signing::gv]:
    Source: 'moulin/majority-full/src/signing.rs' -/
def _root_.moulin_majority_full.signing.gv
  (entered : signing.Entered) (pick1 : pick.Pick) (own : signing.Attempt) :
  Result field.Fp
  := do
  let s := alloc.vec.Vec.deref entered.slots
  let factors ← statistic.factors entered.params pick1.c pick1.cc s
  let i ← statistic.GRAM
  let s1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice field.Fp)
      factors { «end» := i }
  let v ←
    secret.Secret.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      field.Fp.Insts.ZeroizeDefaultIsZeroes) own.gate
  let s2 := alloc.vec.Vec.deref v
  let f ← field.Fp.dot s1 s2
  let i1 ← statistic.GRAM
  let i2 ← statistic.MASKED_NOISE
  let s3 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice field.Fp)
      factors { start := i1, «end» := i2 }
  let v1 ←
    secret.Secret.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      field.Fp.Insts.ZeroizeDefaultIsZeroes) entered.gm
  let s4 := alloc.vec.Vec.deref v1
  let f1 ← field.Fp.dot s3 s4
  let f2 ← field.Fp.Insts.CoreOpsArithAddFpFp.add f f1
  let i3 ← statistic.MASKED_NOISE
  let f3 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice field.Fp)
      factors i3
  let v2 ←
    secret.Secret.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      field.Fp.Insts.ZeroizeDefaultIsZeroes) own.coin
  let f4 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice field.Fp) v2
      0#usize
  let f5 ← field.Fp.Insts.CoreOpsArithMulFpFp.mul f3 f4
  field.Fp.Insts.CoreOpsArithAddFpFp.add f2 f5

/-- [moulin_majority_full::signing::gv_points]: loop body 0:
    Source: 'moulin/majority-full/src/signing.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.signing.gv_points_loop.body
  (entered : signing.Entered)
  (live : Slice (Option (pick.Pick × signing.Attempt)))
  (iter : core.ops.range.Range Std.Usize)
  (points : secret.Secret (alloc.vec.Vec field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (secret.Secret
    (alloc.vec.Vec field.Fp))) (secret.Secret (alloc.vec.Vec field.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done points)
  | some i =>
    let o1 ← Slice.index_usize live i
    match o1 with
    | none => ok (cont (iter1, points))
    | some p =>
      let (pick1, own) := p
      let f ← signing.gv entered pick1 own
      let points1 ←
        secret.SecretVec.push field.Fp.Insts.ZeroizeDefaultIsZeroes points f
      ok (cont (iter1, points1))

/-- [moulin_majority_full::signing::gv_points]: loop 0:
    Source: 'moulin/majority-full/src/signing.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.signing.gv_points_loop
  (iter : core.ops.range.Range Std.Usize) (entered : signing.Entered)
  (live : Slice (Option (pick.Pick × signing.Attempt)))
  (points : secret.Secret (alloc.vec.Vec field.Fp)) :
  Result (secret.Secret (alloc.vec.Vec field.Fp))
  := do
  loop
    (fun (iter1, points1) => signing.gv_points_loop.body entered live iter1
      points1)
    (iter, points)

/-- [moulin_majority_full::signing::gv_points]:
    Source: 'moulin/majority-full/src/signing.rs' -/
def _root_.moulin_majority_full.signing.gv_points
  (entered : signing.Entered)
  (live : Slice (Option (pick.Pick × signing.Attempt))) (participant1 : Bool) :
  Result (secret.Secret (alloc.vec.Vec field.Fp))
  := do
  let i := Slice.len live
  let v := alloc.vec.Vec.with_capacity field.Fp i
  let points ←
    secret.Secret.new (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      field.Fp.Insts.ZeroizeDefaultIsZeroes) v
  if participant1
  then
    let i1 := Slice.len live
    signing.gv_points_loop { start := 0#usize, «end» := i1 } entered live
      points
  else ok points

/-- [moulin_majority_full::signing::tilde]: loop body 0:
    Source: 'moulin/majority-full/src/signing.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.signing.tilde_loop.body
  (w : Slice field.Fq) (image : Slice field.Fq)
  (iter : core.ops.range.Range Std.Usize) (tilde : alloc.vec.Vec Std.U16) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U16)) (alloc.vec.Vec Std.U16))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done tilde)
  | some k =>
    let f ← Slice.index_usize w k
    let f1 ← Slice.index_usize image k
    let f2 ← field.Fq.Insts.CoreOpsArithAddFqFq.add f f1
    let i ← lift.phase f2
    let tilde1 ← alloc.vec.Vec.push tilde i
    ok (cont (iter1, tilde1))

/-- [moulin_majority_full::signing::tilde]: loop 0:
    Source: 'moulin/majority-full/src/signing.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.signing.tilde_loop
  (iter : core.ops.range.Range Std.Usize) (w : Slice field.Fq)
  (image : Slice field.Fq) (tilde : alloc.vec.Vec Std.U16) :
  Result (alloc.vec.Vec Std.U16)
  := do
  loop
    (fun (iter1, tilde1) => signing.tilde_loop.body w image iter1 tilde1)
    (iter, tilde)

/-- [moulin_majority_full::signing::tilde]:
    Source: 'moulin/majority-full/src/signing.rs' -/
def _root_.moulin_majority_full.signing.tilde
  (w : Slice field.Fq) (image : Slice field.Fq) :
  Result (alloc.vec.Vec Std.U16)
  := do
  let i := Slice.len w
  let i1 := Slice.len image
  let count ← if i < i1
              then ok (Slice.len w)
              else ok (Slice.len image)
  let tilde := alloc.vec.Vec.with_capacity Std.U16 count
  signing.tilde_loop { start := 0#usize, «end» := count } w image tilde

/-- [moulin_majority_full::signing::w_points]: loop body 0:
    Source: 'moulin/majority-full/src/signing.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.signing.w_points_loop.body
  (entered : signing.Entered) (attempts : Slice (Option signing.Attempt))
  (iter : core.ops.range.Range Std.Usize)
  (points : secret.Secret (alloc.vec.Vec field.Fq)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (secret.Secret
    (alloc.vec.Vec field.Fq))) (secret.Secret (alloc.vec.Vec field.Fq)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done points)
  | some i =>
    let o1 ← Slice.index_usize attempts i
    match o1 with
    | none => ok (cont (iter1, points))
    | some own =>
      let v ←
        secret.Secret.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
          field.Fq.Insts.ZeroizeDefaultIsZeroes) own.mq
      let s := alloc.vec.Vec.deref v
      let formed ← signing.image entered.key s
      let v1 ←
        secret.Secret.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
          field.Fq.Insts.ZeroizeDefaultIsZeroes) formed
      let s1 := alloc.vec.Vec.deref v1
      let points1 ←
        secret.SecretVec.extend_from_slice
          field.Fq.Insts.ZeroizeDefaultIsZeroes points s1
      ok (cont (iter1, points1))

/-- [moulin_majority_full::signing::w_points]: loop 0:
    Source: 'moulin/majority-full/src/signing.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.signing.w_points_loop
  (iter : core.ops.range.Range Std.Usize) (entered : signing.Entered)
  (attempts : Slice (Option signing.Attempt))
  (points : secret.Secret (alloc.vec.Vec field.Fq)) :
  Result (secret.Secret (alloc.vec.Vec field.Fq))
  := do
  loop
    (fun (iter1, points1) => signing.w_points_loop.body entered attempts iter1
      points1)
    (iter, points)

/-- [moulin_majority_full::signing::w_points]:
    Source: 'moulin/majority-full/src/signing.rs' -/
def _root_.moulin_majority_full.signing.w_points
  (entered : signing.Entered) (attempts : Slice (Option signing.Attempt))
  (participant1 : Bool) (points : secret.Secret (alloc.vec.Vec field.Fq)) :
  Result (secret.Secret (alloc.vec.Vec field.Fq))
  := do
  if participant1
  then
    let i := Slice.len attempts
    signing.w_points_loop { start := 0#usize, «end» := i } entered attempts
      points
  else ok points

/-- [moulin_majority_full::signing::one]:
    Source: 'moulin/majority-full/src/signing.rs' -/
def _root_.moulin_majority_full.signing.one {T : Type} (item : T) : Result (alloc.vec.Vec T) := do
  let list := alloc.vec.Vec.with_capacity T 1#usize
  alloc.vec.Vec.push list item

/-- [moulin_majority_full::signing::run]: loop body 0:
    Source: 'moulin/majority-full/src/signing.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.signing.run_loop0.body
  (mu : Array Std.U8 64#usize) (entered : signing.Entered)
  (w : alloc.vec.Vec field.Fq) (iter : core.ops.range.Range Std.Usize)
  (attempts : alloc.vec.Vec (Option signing.Attempt))
  (live : alloc.vec.Vec (Option (pick.Pick × signing.Attempt))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Option signing.Attempt)) × (alloc.vec.Vec (Option (pick.Pick ×
    signing.Attempt)))) (signing.Entered × (alloc.vec.Vec (Option (pick.Pick ×
    signing.Attempt)))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (entered, live))
  | some i =>
    let i1 ← fips.LEN_K
    let i2 ← i1 * i
    let i3 := alloc.vec.Vec.len w
    if i2 < i3
    then
      let i4 ← i + 1#usize
      let i5 ← fips.LEN_K
      let i6 ← i5 * i4
      let i7 := alloc.vec.Vec.len w
      let «end» ←
        if i6 < i7
        then do
             let i8 ← i + 1#usize
             let i9 ← fips.LEN_K
             i9 * i8
        else ok (alloc.vec.Vec.len w)
      let (o1, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Option
          signing.Attempt)) attempts i
      let (o2, o3) := core.option.Option.take o1
      match o2 with
      | none =>
        let attempts1 := index_mut_back o3
        ok (cont (iter1, attempts1, live))
      | some own =>
        let i8 ← fips.LEN_K
        let i9 ← i8 * i
        let s ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
            field.Fq) w { start := i9, «end» }
        let s1 := alloc.vec.Vec.deref own.image
        let tilde ← signing.tilde s s1
        let s2 := alloc.vec.Vec.deref tilde
        let o4 ← pick.pick entered.table entered.params.margin mu s2
        match o4 with
        | none =>
          let attempts1 := index_mut_back o3
          ok (cont (iter1, attempts1, live))
        | some pick1 =>
          let live1 ← alloc.vec.Vec.push live (some (pick1, own))
          let attempts1 := index_mut_back o3
          ok (cont (iter1, attempts1, live1))
    else ok (cont (iter1, attempts, live))

/-- [moulin_majority_full::signing::run]: loop 0:
    Source: 'moulin/majority-full/src/signing.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.signing.run_loop0
  (iter : core.ops.range.Range Std.Usize) (mu : Array Std.U8 64#usize)
  (attempts : alloc.vec.Vec (Option signing.Attempt))
  (entered : signing.Entered) (w : alloc.vec.Vec field.Fq)
  (live : alloc.vec.Vec (Option (pick.Pick × signing.Attempt))) :
  Result (signing.Entered × (alloc.vec.Vec (Option (pick.Pick ×
    signing.Attempt))))
  := do
  loop
    (fun (iter1, attempts1, live1) => signing.run_loop0.body mu entered w iter1
      attempts1 live1)
    (iter, attempts, live)

/-- [moulin_majority_full::signing::run]: loop body 1:
    Source: 'moulin/majority-full/src/signing.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.signing.run_loop1.body
  (acc : alloc.vec.Vec field.Fp) (iter : core.ops.range.Range Std.Usize)
  (live : alloc.vec.Vec (Option (pick.Pick × signing.Attempt)))
  (accepted : alloc.vec.Vec (pick.Pick × signing.Attempt)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Option (pick.Pick × signing.Attempt))) × (alloc.vec.Vec (pick.Pick ×
    signing.Attempt))) (alloc.vec.Vec (pick.Pick × signing.Attempt)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done accepted)
  | some i =>
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice field.Fp) acc
        i
    let b ← signing.accepts f
    if b
    then
      let (o1, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Option
          (pick.Pick × signing.Attempt))) live i
      let (o2, o3) := core.option.Option.take o1
      match o2 with
      | none =>
        let live1 := index_mut_back o3
        ok (cont (iter1, live1, accepted))
      | some own =>
        let accepted1 ← alloc.vec.Vec.push accepted own
        let live1 := index_mut_back o3
        ok (cont (iter1, live1, accepted1))
    else ok (cont (iter1, live, accepted))

/-- [moulin_majority_full::signing::run]: loop 1:
    Source: 'moulin/majority-full/src/signing.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.signing.run_loop1
  (iter : core.ops.range.Range Std.Usize)
  (live : alloc.vec.Vec (Option (pick.Pick × signing.Attempt)))
  (acc : alloc.vec.Vec field.Fp)
  (accepted : alloc.vec.Vec (pick.Pick × signing.Attempt)) :
  Result (alloc.vec.Vec (pick.Pick × signing.Attempt))
  := do
  loop
    (fun (iter1, live1, accepted1) => signing.run_loop1.body acc iter1 live1
      accepted1)
    (iter, live, accepted)

/-- [moulin_majority_full::signing::run]: loop body 2:
    Source: 'moulin/majority-full/src/signing.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.signing.run_loop2.body
  (opened : alloc.vec.Vec field.Fp) (iter : core.ops.range.Range Std.Usize)
  (ones : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done ones)
  | some i =>
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice field.Fp)
        opened i
    let i1 ← field.Fp.value f
    if i1 = 1#u64
    then let ones1 ← ones + 1#usize
         ok (cont (iter1, ones1))
    else ok (cont (iter1, ones))

/-- [moulin_majority_full::signing::run]: loop 2:
    Source: 'moulin/majority-full/src/signing.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.signing.run_loop2
  (iter : core.ops.range.Range Std.Usize) (opened : alloc.vec.Vec field.Fp)
  (ones : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, ones1) => signing.run_loop2.body opened iter1 ones1)
    (iter, ones)

/-- [moulin_majority_full::signing::run]:
    Source: 'moulin/majority-full/src/signing.rs' -/
def _root_.moulin_majority_full.signing.run
  {P : Type} (openOpenerInst : open.Opener P) (role : P)
  (signing1 : signing.Signing) :
  Result ((core.result.Result (alloc.vec.Vec (pick.Pick × signing.Attempt))
    End) × P)
  := do
  let o ← openOpenerInst.prepRunningInst.link role
  let participant1 := core.option.Option.is_some o
  let entered ←
    alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global signing1.entered
  let v ← rounds.empty wire.Name.Signing
  let v1 ← signing.one (alloc.vec.Vec.new Std.U8)
  let (r, role1) ← openOpenerInst.prepRunningInst.carry role v v1
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let i := alloc.vec.Vec.len signing1.attempts
    let i1 ← fips.LEN_K
    let i2 ← i1 * i
    let v2 := alloc.vec.Vec.with_capacity field.Fq i2
    let points ←
      secret.Secret.new (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        field.Fq.Insts.ZeroizeDefaultIsZeroes) v2
    let s := alloc.vec.Vec.deref signing1.attempts
    let points1 ← signing.w_points entered s participant1 points
    let i3 := alloc.vec.Vec.len signing1.attempts
    let i4 ← fips.LEN_K
    let i5 ← i4 * i3
    let (r1, role2) ←
      open.spread_and_list field.Fq.Insts.Moulin_majority_fullOpenOpens
        openOpenerInst role1
        (Array.make 2#usize [ wire.Name.W, wire.Name.WListed ]) points1 i5
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let i6 := alloc.vec.Vec.len signing1.attempts
      let (entered1, live) ←
        signing.run_loop0 { start := 0#usize, «end» := i6 } signing1.mu
          signing1.attempts entered val (alloc.vec.Vec.new (Option (pick.Pick ×
          signing.Attempt)))
      let b ← alloc.vec.Vec.is_empty Global live
      if b
      then
        ok (core.result.Result.Ok (alloc.vec.Vec.new (pick.Pick ×
          signing.Attempt)), role2)
      else
        let s1 := alloc.vec.Vec.deref live
        let formed ← signing.gv_points entered1 s1 participant1
        let s2 := alloc.vec.Vec.deref live
        let v3 ← signing.challenges s2
        let i7 := alloc.vec.Vec.len live
        let (r2, role3) ←
          open.list_named field.Fp.Insts.Moulin_majority_fullOpenOpens
            openOpenerInst role2 wire.Name.Gv v3 formed i7
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue val1 =>
          let s3 := alloc.vec.Vec.deref live
          let s4 := alloc.vec.Vec.deref val1
          let formed1 ← signing.acc_points entered1 s3 s4 participant1
          let i8 := alloc.vec.Vec.len live
          let (r3, role4) ←
            open.list field.Fp.Insts.Moulin_majority_fullOpenOpens
              openOpenerInst role3 wire.Name.Acc formed1 i8
          let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
          match cf3 with
          | core.ops.control_flow.ControlFlow.Continue val2 =>
            let i9 := alloc.vec.Vec.len live
            let i10 := alloc.vec.Vec.len val2
            let count ←
              if i9 < i10
              then ok (alloc.vec.Vec.len live)
              else ok (alloc.vec.Vec.len val2)
            let accepted ←
              signing.run_loop1 { start := 0#usize, «end» := count } live val2
                (alloc.vec.Vec.new (pick.Pick × signing.Attempt))
            let opened ← core.hint.black_box val2
            let i11 := alloc.vec.Vec.len opened
            let ones ←
              signing.run_loop2 { start := 0#usize, «end» := i11 } opened
                0#usize
            let i12 := alloc.vec.Vec.len accepted
            guard.hold (i12 = ones)
            ok (core.result.Result.Ok accepted, role4)
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r4 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                (alloc.vec.Vec (pick.Pick × signing.Attempt))
                (core.convert.FromSame End) residual
            ok (r4, role4)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r3 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (alloc.vec.Vec (pick.Pick × signing.Attempt))
              (core.convert.FromSame End) residual
          ok (r3, role3)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec (pick.Pick × signing.Attempt)) (core.convert.FromSame
          End) residual
      ok (r2, role2)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec (pick.Pick × signing.Attempt)) (core.convert.FromSame
        End) residual
    ok (r1, role1)

/-- [moulin_majority_full::signing::{moulin_majority_full::signing::Attempts}::left]: loop body 0:
    Source: 'moulin/majority-full/src/signing.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.signing.Attempts.left_loop.body
  (v : alloc.vec.Vec (Option signing.Attempt))
  (iter : core.ops.range.Range Std.Usize) (left : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done left)
  | some number =>
    let o1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Option
        signing.Attempt)) v number
    let b := core.option.Option.is_some o1
    if b
    then
      let i ← lift (UScalar.cast .U8 number)
      let left1 ← alloc.vec.Vec.push left i
      ok (cont (iter1, left1))
    else ok (cont (iter1, left))

/-- [moulin_majority_full::signing::{moulin_majority_full::signing::Attempts}::left]: loop 0:
    Source: 'moulin/majority-full/src/signing.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.signing.Attempts.left_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Option signing.Attempt)) (left : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, left1) => signing.Attempts.left_loop.body v iter1 left1)
    (iter, left)

/-- [moulin_majority_full::signing::{moulin_majority_full::signing::Attempts}::left]:
    Source: 'moulin/majority-full/src/signing.rs' -/
def _root_.moulin_majority_full.signing.Attempts.left
  (self : signing.Attempts) : Result (alloc.vec.Vec Std.U8) := do
  let i := alloc.vec.Vec.len self.attempts
  signing.Attempts.left_loop { start := 0#usize, «end» := i } self.attempts
    (alloc.vec.Vec.new Std.U8)

/-- [moulin_majority_full::signing::{moulin_majority_full::signing::Attempts}::holds]:
    Source: 'moulin/majority-full/src/signing.rs' -/
def _root_.moulin_majority_full.signing.Attempts.holds
  (self : signing.Attempts) (number : Std.U8) : Result Bool := do
  let number1 ← lift (UScalar.cast .Usize number)
  let i := alloc.vec.Vec.len self.attempts
  if number1 < i
  then
    let o ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Option
        signing.Attempt)) self.attempts number1
    ok (core.option.Option.is_some o)
  else ok false

/-- [moulin_majority_full::signing::{moulin_majority_full::signing::Attempts}::take]: loop body 0:
    Source: 'moulin/majority-full/src/signing.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.signing.Attempts.take_loop0.body
  (self : signing.Attempts) (numbers : alloc.vec.Vec Std.U8)
  (iter : core.ops.range.Range Std.Usize) (left : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done left)
  | some i =>
    if left
    then
      let i1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8)
          numbers i
      let left1 ← signing.Attempts.holds self i1
      ok (cont (iter1, left1))
    else ok (cont (iter1, false))

/-- [moulin_majority_full::signing::{moulin_majority_full::signing::Attempts}::take]: loop 0:
    Source: 'moulin/majority-full/src/signing.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.signing.Attempts.take_loop0
  (iter : core.ops.range.Range Std.Usize) (self : signing.Attempts)
  (numbers : alloc.vec.Vec Std.U8) (left : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, left1) => signing.Attempts.take_loop0.body self numbers iter1
      left1)
    (iter, left)

/-- [moulin_majority_full::signing::{moulin_majority_full::signing::Attempts}::take]: loop body 1:
    Source: 'moulin/majority-full/src/signing.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.signing.Attempts.take_loop1.body
  (numbers : alloc.vec.Vec Std.U8) (iter : core.ops.range.Range Std.Usize)
  (self : signing.Attempts) (attempts : alloc.vec.Vec (Option signing.Attempt))
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × signing.Attempts ×
    (alloc.vec.Vec (Option signing.Attempt))) (signing.Attempts ×
    (alloc.vec.Vec (Option signing.Attempt))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, attempts))
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8)
        numbers i
    let number ← lift (UScalar.cast .Usize i1)
    let i2 := alloc.vec.Vec.len self.attempts
    if number < i2
    then
      let (o1, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Option
          signing.Attempt)) self.attempts number
      let (o2, o3) := core.option.Option.take o1
      match o2 with
      | none =>
        let v := index_mut_back o3
        ok (cont (iter1, { self with attempts := v }, attempts))
      | some _ =>
        let attempts1 ← alloc.vec.Vec.push attempts o2
        let v := index_mut_back o3
        ok (cont (iter1, { self with attempts := v }, attempts1))
    else ok (cont (iter1, self, attempts))

/-- [moulin_majority_full::signing::{moulin_majority_full::signing::Attempts}::take]: loop 1:
    Source: 'moulin/majority-full/src/signing.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.signing.Attempts.take_loop1
  (iter : core.ops.range.Range Std.Usize) (self : signing.Attempts)
  (numbers : alloc.vec.Vec Std.U8)
  (attempts : alloc.vec.Vec (Option signing.Attempt)) :
  Result (signing.Attempts × (alloc.vec.Vec (Option signing.Attempt)))
  := do
  loop
    (fun (iter1, self1, attempts1) => signing.Attempts.take_loop1.body numbers
      iter1 self1 attempts1)
    (iter, self, attempts)

/-- [moulin_majority_full::signing::{moulin_majority_full::signing::Attempts}::take]: loop body 2:
    Source: 'moulin/majority-full/src/signing.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.signing.Attempts.take_loop2.body
  (numbers : alloc.vec.Vec Std.U8)
  (marks : alloc.vec.Vec (Option signing.Attempt))
  (iter : core.ops.range.Range Std.Usize) (cleared : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done cleared)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8)
        numbers i
    let number ← lift (UScalar.cast .Usize i1)
    if cleared
    then
      let i2 := alloc.vec.Vec.len marks
      if number >= i2
      then ok (cont (iter1, true))
      else
        let o1 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Option
            signing.Attempt)) marks number
        let cleared1 := core.option.Option.is_none o1
        ok (cont (iter1, cleared1))
    else ok (cont (iter1, false))

/-- [moulin_majority_full::signing::{moulin_majority_full::signing::Attempts}::take]: loop 2:
    Source: 'moulin/majority-full/src/signing.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.signing.Attempts.take_loop2
  (iter : core.ops.range.Range Std.Usize) (numbers : alloc.vec.Vec Std.U8)
  (marks : alloc.vec.Vec (Option signing.Attempt)) (cleared : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, cleared1) => signing.Attempts.take_loop2.body numbers marks
      iter1 cleared1)
    (iter, cleared)

/-- [moulin_majority_full::signing::{moulin_majority_full::signing::Attempts}::take]:
    Source: 'moulin/majority-full/src/signing.rs' -/
def _root_.moulin_majority_full.signing.Attempts.take
  (self : signing.Attempts) (approved : Bool) (attempts : Slice Std.U8)
  (message : Slice Std.U8) :
  Result ((core.result.Result signing.Signing End) × signing.Attempts)
  := do
  let o ← task.rising attempts
  let numbers ←
    match o with
    | none => ok (alloc.vec.Vec.new Std.U8)
    | some numbers1 => ok numbers1
  let i := alloc.vec.Vec.len numbers
  let left ←
    signing.Attempts.take_loop0 { start := 0#usize, «end» := i } self numbers
      true
  let left1 : Bool ←
    if approved
    then
      do
      let b ← alloc.vec.Vec.is_empty Global numbers
      if b
      then ok false
      else ok left
    else ok false
  let r ← check Test.FreshAttempts left1
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let i1 := alloc.vec.Vec.len numbers
    let (self1, attempts1) ←
      signing.Attempts.take_loop1 { start := 0#usize, «end» := i1 } self
        numbers (alloc.vec.Vec.new (Option signing.Attempt))
    let marks ← core.hint.black_box self1.attempts
    let i2 := alloc.vec.Vec.len numbers
    let cleared ←
      signing.Attempts.take_loop2 { start := 0#usize, «end» := i2 } numbers
        marks true
    guard.hold cleared
    let a ←
      alloc.sync.Arc.Insts.CoreCloneClone.clone
        alloc.alloc.Global.Insts.CoreAllocAllocatorClone self1.entered
    let e ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self1.entered
    let a1 ← fips.PublicKey.mu e.key message
    ok (core.result.Result.Ok
      { entered := a, mu := a1, attempts := attempts1 }, self1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        signing.Signing (core.convert.FromSame End) residual
    ok (r1, self)

/-- [moulin_majority_full::signing::answer]: loop body 0:
    Source: 'moulin/majority-full/src/signing.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.signing.answer_loop.body
  (s : secret.Secret (alloc.vec.Vec field.Fq))
  (csq : secret.Secret (alloc.vec.Vec field.Fq))
  (iter : core.ops.range.Range Std.Usize)
  (answer : secret.Secret (alloc.vec.Vec field.Fq)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (secret.Secret
    (alloc.vec.Vec field.Fq))) (secret.Secret (alloc.vec.Vec field.Fq)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done answer)
  | some k =>
    let v ←
      secret.Secret.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        field.Fq.Insts.ZeroizeDefaultIsZeroes) s
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice field.Fq) v k
    let v1 ←
      secret.Secret.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        field.Fq.Insts.ZeroizeDefaultIsZeroes) csq
    let f1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice field.Fq) v1 k
    let f2 ← field.Fq.Insts.CoreOpsArithAddFqFq.add f f1
    let answer1 ←
      secret.SecretVec.push field.Fq.Insts.ZeroizeDefaultIsZeroes answer f2
    ok (cont (iter1, answer1))

/-- [moulin_majority_full::signing::answer]: loop 0:
    Source: 'moulin/majority-full/src/signing.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.signing.answer_loop
  (iter : core.ops.range.Range Std.Usize)
  (s : secret.Secret (alloc.vec.Vec field.Fq))
  (csq : secret.Secret (alloc.vec.Vec field.Fq))
  (answer : secret.Secret (alloc.vec.Vec field.Fq)) :
  Result (secret.Secret (alloc.vec.Vec field.Fq))
  := do
  loop
    (fun (iter1, answer1) => signing.answer_loop.body s csq iter1 answer1)
    (iter, answer)

/-- [moulin_majority_full::signing::answer]:
    Source: 'moulin/majority-full/src/signing.rs' -/
def _root_.moulin_majority_full.signing.answer
  (entered : signing.Entered) (pick1 : pick.Pick) (own : signing.Attempt) :
  Result (secret.Secret (alloc.vec.Vec field.Fq))
  := do
  let c ← fips.Challenge.sample pick1.ctilde
  let v ←
    secret.Secret.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      field.Fq.Insts.ZeroizeDefaultIsZeroes) entered.sq
  let s := alloc.vec.Vec.deref v
  let v1 ← fips.Challenge.times c s
  let csq ←
    secret.Secret.new (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      field.Fq.Insts.ZeroizeDefaultIsZeroes) v1
  let v2 ←
    secret.Secret.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      field.Fq.Insts.ZeroizeDefaultIsZeroes) own.mq
  let i := alloc.vec.Vec.len v2
  let v3 ←
    secret.Secret.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      field.Fq.Insts.ZeroizeDefaultIsZeroes) csq
  let i1 := alloc.vec.Vec.len v3
  let count ←
    if i < i1
    then
      do
      let v4 ←
        secret.Secret.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
          field.Fq.Insts.ZeroizeDefaultIsZeroes) own.mq
      ok (alloc.vec.Vec.len v4)
    else
      do
      let v4 ←
        secret.Secret.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
          field.Fq.Insts.ZeroizeDefaultIsZeroes) csq
      ok (alloc.vec.Vec.len v4)
  let v4 := alloc.vec.Vec.with_capacity field.Fq count
  let answer ←
    secret.Secret.new (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      field.Fq.Insts.ZeroizeDefaultIsZeroes) v4
  signing.answer_loop { start := 0#usize, «end» := count } own.mq csq answer

/-- [moulin_majority_full::signing::last_points]: loop body 0:
    Source: 'moulin/majority-full/src/signing.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.signing.last_points_loop.body
  (entered : signing.Entered)
  (accepted : alloc.vec.Vec (pick.Pick × signing.Attempt))
  (iter : core.ops.range.Range Std.Usize)
  (points : secret.Secret (alloc.vec.Vec field.Fq)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (secret.Secret
    (alloc.vec.Vec field.Fq))) (secret.Secret (alloc.vec.Vec field.Fq)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done points)
  | some i =>
    let (pick1, own) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (pick.Pick ×
        signing.Attempt)) accepted i
    let formed ← signing.answer entered pick1 own
    let v ←
      secret.Secret.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        field.Fq.Insts.ZeroizeDefaultIsZeroes) formed
    let s := alloc.vec.Vec.deref v
    let points1 ←
      secret.SecretVec.extend_from_slice field.Fq.Insts.ZeroizeDefaultIsZeroes
        points s
    ok (cont (iter1, points1))

/-- [moulin_majority_full::signing::last_points]: loop 0:
    Source: 'moulin/majority-full/src/signing.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.signing.last_points_loop
  (iter : core.ops.range.Range Std.Usize) (entered : signing.Entered)
  (accepted : alloc.vec.Vec (pick.Pick × signing.Attempt))
  (points : secret.Secret (alloc.vec.Vec field.Fq)) :
  Result (secret.Secret (alloc.vec.Vec field.Fq))
  := do
  loop
    (fun (iter1, points1) => signing.last_points_loop.body entered accepted
      iter1 points1)
    (iter, points)

/-- [moulin_majority_full::signing::last_points]:
    Source: 'moulin/majority-full/src/signing.rs' -/
def _root_.moulin_majority_full.signing.last_points
  (entered : signing.Entered)
  (accepted : alloc.vec.Vec (pick.Pick × signing.Attempt))
  (points : secret.Secret (alloc.vec.Vec field.Fq)) :
  Result (secret.Secret (alloc.vec.Vec field.Fq))
  := do
  let i := alloc.vec.Vec.len accepted
  signing.last_points_loop { start := 0#usize, «end» := i } entered accepted
    points

/-- [moulin_majority_full::signing::sign_on]:
    Source: 'moulin/majority-full/src/signing.rs' -/
def _root_.moulin_majority_full.signing.sign_on
  (link1 : link.Link) (signing1 : signing.Signing) :
  Result ((core.result.Result (Option (alloc.vec.Vec Std.U8)) End) × link.Link)
  := do
  let entered ←
    alloc.sync.Arc.Insts.CoreCloneClone.clone
      alloc.alloc.Global.Insts.CoreAllocAllocatorClone signing1.entered
  let (r, link2) ←
    signing.run link.Link.Insts.Moulin_majority_fullOpenOpener link1 signing1
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let count := alloc.vec.Vec.len val
    let i := alloc.vec.Vec.len val
    let i1 ← fips.LEN_L
    let i2 ← i1 * i
    let v := alloc.vec.Vec.with_capacity field.Fq i2
    let points ←
      secret.Secret.new (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        field.Fq.Insts.ZeroizeDefaultIsZeroes) v
    let e ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global entered
    let points1 ← signing.last_points e val points
    if count > 0#usize
    then
      let f ← signing.last count
      let s ← lift (Array.to_slice (Array.make 1#usize [ f ]))
      let v1 ←
        secret.Secret.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
          field.Fq.Insts.ZeroizeDefaultIsZeroes) points1
      let s1 := alloc.vec.Vec.deref v1
      let v2 ←
        wire.write_values field.Fq.Insts.Moulin_majority_fullFieldScalar s1
      let v3 ← signing.one v2
      let v4 ← link.Link.last link2 s v3
      ok (core.result.Result.Ok (some v4), link2)
    else ok (core.result.Result.Ok none, link2)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (Option (alloc.vec.Vec Std.U8)) (core.convert.FromSame End) residual
    ok (r1, link2)

end moulin_majority_full
