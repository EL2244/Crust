-- Written by code/translate.sh from the crate glaze-helped. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.PingoHelpedKeys.Types
import Rust.PingoHelpedKeys.Funs.Key
import Rust.PingoHelpedKeys.Funs.Pieces
import Rust.PingoHelpedKeys.Funs.Rows
import Rust.PingoHelpedKeys.Funs.ZeroizeSrcLib
import Rust.PingoKeys.Models
import Rust.Std.Extra.MixedEq
import Rust.Std.Extra.TryReserve
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_helped

variable [X : pingo.Keys]

/-- [glaze_helped::keygen::KEYS]
    Source: 'glaze/helped/src/keygen.rs' -/
@[global_simps, irreducible]
def _root_.glaze_helped.keygen.KEYS : Result Std.Usize := pingo.ext.IDENTITY + pingo.ext.KEM

/-- [glaze_helped::keygen::CONTEXT]
    Source: 'glaze/helped/src/keygen.rs' -/
@[global_simps, irreducible]
def _root_.glaze_helped.keygen.CONTEXT : Slice Std.U8 :=
  Array.to_slice
    (Array.make 13#usize [
      112#u8, 105#u8, 110#u8, 103#u8, 111#u8, 47#u8, 99#u8, 101#u8, 114#u8,
      116#u8, 105#u8, 102#u8, 121#u8
      ])

/-- [glaze_helped::keygen::absorb]:
    Source: 'glaze/helped/src/keygen.rs' -/
def _root_.glaze_helped.keygen.absorb
  (x : mldsa.keccak.Xof) (parts : Slice (Slice Std.U8)) («from» : Std.Usize) :
  Result mldsa.keccak.Xof
  := do
  let i := Slice.len parts
  if «from» < i
  then
    let s ← Slice.index_usize parts «from»
    let _ ← Slice.index_usize parts «from»
    let x1 ← mldsa.keccak.Xof.absorb x s
    let i1 ← «from» + 1#usize
    keygen.absorb x1 parts i1
  else ok x
partial_fixpoint

/-- [glaze_helped::keygen::hash]:
    Source: 'glaze/helped/src/keygen.rs' -/
def _root_.glaze_helped.keygen.hash
  (label : Slice Std.U8) (parts : Slice (Slice Std.U8)) :
  Result mldsa.keccak.Xof
  := do
  let x ← mldsa.keccak.Xof.labelled label
  keygen.absorb x parts 0#usize

/-- [glaze_helped::keygen::number]:
    Source: 'glaze/helped/src/keygen.rs' -/
def _root_.glaze_helped.keygen.number (i : Std.Usize) : Result (Array Std.U8 2#usize) := do
  pingo.hash.number i

/-- [glaze_helped::keygen::certifies]:
    Source: 'glaze/helped/src/keygen.rs' -/
def _root_.glaze_helped.keygen.certifies
  (kid : Array Std.U8 64#usize) (j : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let s ← lift (Array.to_slice kid)
  let out ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
  let a ← keygen.number j
  let s1 ← lift (Array.to_slice a)
  alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s1

/-- [glaze_helped::keygen::secret]:
    Source: 'glaze/helped/src/keygen.rs' -/
def _root_.glaze_helped.keygen.secret
  (N : Std.Usize) (x : mldsa.keccak.Xof) :
  Result (zeroize.Zeroizing (Array Std.U8 N))
  := do
  let a := Array.repeat N 0#u8
  let out ←
    zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize N
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a
  let s ← mldsa.keccak.Xof.finish x
  let (a1, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (Array.Insts.ZeroizeZeroize N (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) out
  let (s1, index_mut_back) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a1 ()
  let (_, s2) ← mldsa.keccak.Stream.squeeze s s1
  let a2 := index_mut_back s2
  ok (deref_mut_back a2)

/-- [glaze_helped::keygen::same]: loop body 0:
    Source: 'glaze/helped/src/keygen.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.keygen.same_loop.body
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

/-- [glaze_helped::keygen::same]: loop 0:
    Source: 'glaze/helped/src/keygen.rs' -/
@[rust_loop]
def _root_.glaze_helped.keygen.same_loop
  (iter : core.ops.range.Range Std.Usize) (a : Slice Std.U8) (b : Slice Std.U8)
  (d : Std.U8) :
  Result Std.U8
  := do
  loop
    (fun (iter1, d1) => keygen.same_loop.body a b iter1 d1)
    (iter, d)

/-- [glaze_helped::keygen::same]:
    Source: 'glaze/helped/src/keygen.rs' -/
def _root_.glaze_helped.keygen.same (a : Slice Std.U8) (b : Slice Std.U8) : Result Bool := do
  let i := Slice.len a
  let d ← keygen.same_loop { start := 0#usize, «end» := i } a b 0#u8
  let i1 ← core.hint.black_box d
  ct.open core.core.marker.CopyBool (i1 = 0#u8)

/-- [glaze_helped::keygen::whole]: loop body 0:
    Source: 'glaze/helped/src/keygen.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.keygen.whole_loop.body
  (keys : Slice (alloc.vec.Vec Std.U8)) (iter : core.ops.range.Range Std.Usize)
  (ok1 : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done ok1)
  | some j =>
    let v ← Slice.index_usize keys j
    let i := alloc.vec.Vec.len v
    let i1 ← keygen.KEYS
    ok (cont (iter1, ok1 && (i = i1)))

/-- [glaze_helped::keygen::whole]: loop 0:
    Source: 'glaze/helped/src/keygen.rs' -/
@[rust_loop]
def _root_.glaze_helped.keygen.whole_loop
  (iter : core.ops.range.Range Std.Usize) (keys : Slice (alloc.vec.Vec Std.U8))
  (ok1 : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, ok2) => keygen.whole_loop.body keys iter1 ok2)
    (iter, ok1)

/-- [glaze_helped::keygen::whole]:
    Source: 'glaze/helped/src/keygen.rs' -/
def _root_.glaze_helped.keygen.whole (keys : Slice (alloc.vec.Vec Std.U8)) : Result Bool := do
  let i := Slice.len keys
  keygen.whole_loop { start := 0#usize, «end» := i } keys true

/-- [glaze_helped::keygen::reserve]:
    Source: 'glaze/helped/src/keygen.rs' -/
def _root_.glaze_helped.keygen.reserve
  (out : alloc.vec.Vec Std.U8) (more : Std.Usize) :
  Result ((core.result.Result Unit pingo.Abort) × (alloc.vec.Vec Std.U8))
  := do
  let (r, out1) ← alloc.vec.Vec.try_reserve_exact Global out more
  let b ← core.result.Result.is_ok r
  if b
  then ok (core.result.Result.Ok (), out1)
  else ok (core.result.Result.Err pingo.Abort.Own, out1)

/-- [glaze_helped::keygen::append]:
    Source: 'glaze/helped/src/keygen.rs' -/
def _root_.glaze_helped.keygen.append
  (out : alloc.vec.Vec Std.U8) (more : Slice Std.U8) :
  Result ((core.result.Result Unit pingo.Abort) × (alloc.vec.Vec Std.U8))
  := do
  let i := Slice.len more
  let (r, out1) ← keygen.reserve out i
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let out2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 more
    ok (core.result.Result.Ok (), out2)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame pingo.Abort) residual
    ok (r1, out1)

/-- [glaze_helped::keygen::describe]: loop body 0:
    Source: 'glaze/helped/src/keygen.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.keygen.describe_loop.body
  (keys : Slice (alloc.vec.Vec Std.U8)) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let v ← Slice.index_usize keys j
    let s := alloc.vec.Vec.deref v
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
    ok (cont (iter1, out1))

/-- [glaze_helped::keygen::describe]: loop 0:
    Source: 'glaze/helped/src/keygen.rs' -/
@[rust_loop]
def _root_.glaze_helped.keygen.describe_loop
  (iter : core.ops.range.Range Std.Usize) (keys : Slice (alloc.vec.Vec Std.U8))
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => keygen.describe_loop.body keys iter1 out1)
    (iter, out)

/-- [glaze_helped::keygen::describe]:
    Source: 'glaze/helped/src/keygen.rs' -/
def _root_.glaze_helped.keygen.describe
  (plan : rows.Plan) (keys : Slice (alloc.vec.Vec Std.U8)) :
  Result (core.result.Result (alloc.vec.Vec Std.U8) pingo.Abort)
  := do
  let b ← keygen.whole keys
  if b
  then
    let i := Slice.len keys
    let r ← rows.Plan.impl.row plan
    if i != r.base.n
    then ok (core.result.Result.Err pingo.Abort.Malformed)
    else
      let out ← rows.Plan.bytes plan
      let i1 := Slice.len keys
      let i2 ← keygen.KEYS
      let i3 ← i2 * i1
      let (r1, out1) ← keygen.reserve out i3
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let i4 := Slice.len keys
        let out2 ←
          keygen.describe_loop { start := 0#usize, «end» := i4 } keys out1
        ok (core.result.Result.Ok out2)
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame pingo.Abort) residual
  else ok (core.result.Result.Err pingo.Abort.Malformed)

/-- [glaze_helped::keygen::{glaze_helped::keygen::Setup}::kem]:
    Source: 'glaze/helped/src/keygen.rs' -/
def _root_.glaze_helped.keygen.Setup.kem
  (self : keygen.Setup) (j : Std.Usize) : Result (Slice Std.U8) := do
  let i ← keygen.KEYS
  let i1 ← i * j
  let i2 ← i1 + pingo.ext.IDENTITY
  let i3 ← j + 1#usize
  let i4 ← keygen.KEYS
  let i5 ← i4 * i3
  alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
    self.keys { start := i2, «end» := i5 }

/-- [glaze_helped::keygen::{glaze_helped::keygen::Setup}::identity]:
    Source: 'glaze/helped/src/keygen.rs' -/
def _root_.glaze_helped.keygen.Setup.identity
  (self : keygen.Setup) (j : Std.Usize) : Result (Slice Std.U8) := do
  let i ← keygen.KEYS
  let i1 ← i * j
  let i2 ← keygen.KEYS
  let i3 ← i2 * j
  let i4 ← i3 + pingo.ext.IDENTITY
  alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
    self.keys { start := i1, «end» := i4 }

/-- [glaze_helped::keygen::{glaze_helped::keygen::Setup}::apart]:
    Source: 'glaze/helped/src/keygen.rs' -/
def _root_.glaze_helped.keygen.Setup.apart
  (self : keygen.Setup) (j : Std.Usize) (l : Std.Usize) : Result Bool := do
  let s ← keygen.Setup.kem self j
  let s1 ← keygen.Setup.kem self l
  let b ←
    core.cmp.impls.PartialEqShared.ne (Slice.Insts.CoreCmpPartialEqSlice
      core.cmp.PartialEqU8) s s1
  if b
  then
    let s2 ← keygen.Setup.identity self j
    let s3 ← keygen.Setup.identity self l
    core.cmp.impls.PartialEqShared.ne (Slice.Insts.CoreCmpPartialEqSlice
      core.cmp.PartialEqU8) s2 s3
  else ok false

/-- [glaze_helped::keygen::{glaze_helped::keygen::Setup}::fine]: loop body 0:
    Source: 'glaze/helped/src/keygen.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.keygen.Setup.fine_loop.body
  (self : keygen.Setup) (j : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (fine : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done fine)
  | some l => let b ← keygen.Setup.apart self j l
              ok (cont (iter1, fine && b))

/-- [glaze_helped::keygen::{glaze_helped::keygen::Setup}::fine]: loop 0:
    Source: 'glaze/helped/src/keygen.rs' -/
@[rust_loop]
def _root_.glaze_helped.keygen.Setup.fine_loop
  (iter : core.ops.range.Range Std.Usize) (self : keygen.Setup) (j : Std.Usize)
  (fine : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, fine1) => keygen.Setup.fine_loop.body self j iter1 fine1)
    (iter, fine)

/-- [glaze_helped::keygen::{glaze_helped::keygen::Setup}::fine]:
    Source: 'glaze/helped/src/keygen.rs' -/
def _root_.glaze_helped.keygen.Setup.fine (self : keygen.Setup) (j : Std.Usize) : Result Bool := do
  let s ← keygen.Setup.kem self j
  let fine ← pingo.ext.kem_valid s
  keygen.Setup.fine_loop { start := 0#usize, «end» := j } self j fine

/-- [glaze_helped::keygen::{glaze_helped::keygen::Setup}::fields]:
    Source: 'glaze/helped/src/keygen.rs' -/
def _root_.glaze_helped.keygen.Setup.fields
  (description : Slice Std.U8) :
  Result (core.result.Result (rows.Plan × (alloc.vec.Vec Std.U8)) pingo.Abort)
  := do
  let r ← pingo.wire.Reader.new description
  let (r1, r2) ← rows.Plan.read r
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let r3 ← rows.Plan.impl.row val
    let i ← keygen.KEYS
    let i1 ← i * r3.base.n
    let (r4, r5) ← pingo.wire.Reader.take r2 i1
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r4
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let r6 ← pingo.memory.copy val1
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r6
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        let r7 ← pingo.wire.Reader.done r5
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r7
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          ok (core.result.Result.Ok (val, val2))
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (rows.Plan × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
            pingo.Abort) residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (rows.Plan × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
          pingo.Abort) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (rows.Plan × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
        pingo.Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (rows.Plan × (alloc.vec.Vec Std.U8)) (core.convert.FromSame pingo.Abort)
      residual

/-- [glaze_helped::keygen::{glaze_helped::keygen::Setup}::read]: loop body 0:
    Source: 'glaze/helped/src/keygen.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.keygen.Setup.read_loop.body
  (n : Std.Usize) (plan : rows.Plan) (a : Array Std.U8 64#usize)
  (keys : alloc.vec.Vec Std.U8) (v : alloc.vec.Vec (Std.U64 × Std.Usize))
  (v1 : alloc.vec.Vec Std.Usize) (iter : core.ops.range.Range Std.Usize) :
  Result (ControlFlow (core.ops.range.Range Std.Usize) (core.result.Result
    keygen.Setup pingo.Abort))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none =>
    ok (done (core.result.Result.Ok
      { plan, n, did := a, keys, seeds := v, counts := v1 }))
  | some j =>
    let b ←
      keygen.Setup.fine { plan, n, did := a, keys, seeds := v, counts := v1 } j
    if b
    then ok (cont iter1)
    else ok (done (core.result.Result.Err pingo.Abort.Refused))

/-- [glaze_helped::keygen::{glaze_helped::keygen::Setup}::read]: loop 0:
    Source: 'glaze/helped/src/keygen.rs' -/
@[rust_loop]
def _root_.glaze_helped.keygen.Setup.read_loop
  (iter : core.ops.range.Range Std.Usize) (n : Std.Usize) (plan : rows.Plan)
  (a : Array Std.U8 64#usize) (keys : alloc.vec.Vec Std.U8)
  (v : alloc.vec.Vec (Std.U64 × Std.Usize)) (v1 : alloc.vec.Vec Std.Usize) :
  Result (core.result.Result keygen.Setup pingo.Abort)
  := do
  loop
    (fun iter1 => keygen.Setup.read_loop.body n plan a keys v v1 iter1)
    iter

/-- [glaze_helped::keygen::{glaze_helped::keygen::Setup}::read]:
    Source: 'glaze/helped/src/keygen.rs' -/
def _root_.glaze_helped.keygen.Setup.read
  (description : Slice Std.U8) :
  Result (core.result.Result keygen.Setup pingo.Abort)
  := do
  let r ← keygen.Setup.fields description
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (plan, keys) := val
    let r1 ← rows.Plan.impl.row plan
    let a ← pingo.keygen.digest description
    let i ← r1.base.n * r1.base.n
    let v ← alloc.vec.from_elem core.clone.CloneUsize 0#usize i
    keygen.Setup.read_loop { start := 0#usize, «end» := r1.base.n } r1.base.n
      plan a keys (alloc.vec.Vec.new (Std.U64 × Std.Usize)) v
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      keygen.Setup (core.convert.FromSame pingo.Abort) residual

/-- [glaze_helped::keygen::{glaze_helped::keygen::Setup}::part]:
    Source: 'glaze/helped/src/keygen.rs' -/
def _root_.glaze_helped.keygen.Setup.part (self : keygen.Setup) : Result Std.Usize := do
  let r ← rows.Plan.impl.row self.plan
  let i ← key.fraction_len r
  let i1 ← pingo.key.IMAGE
  i + i1

/-- [glaze_helped::keygen::{glaze_helped::keygen::Setup}::certifier]:
    Source: 'glaze/helped/src/keygen.rs' -/
def _root_.glaze_helped.keygen.Setup.certifier
  (self : keygen.Setup) (kid : Array Std.U8 64#usize) (j : Std.Usize)
  (sig : Slice Std.U8) :
  Result Bool
  := do
  let s ← keygen.Setup.identity self j
  let v ← keygen.certifies kid j
  let s1 := alloc.vec.Vec.deref v
  pingo.ext.verify s keygen.CONTEXT s1 sig

/-- [glaze_helped::keygen::{glaze_helped::keygen::Setup}::serves]:
    Source: 'glaze/helped/src/keygen.rs' -/
def _root_.glaze_helped.keygen.Setup.serves
  (self : keygen.Setup) (served : Array Std.U8 64#usize) :
  Result (core.result.Result keygen.Setup pingo.Abort)
  := do
  let b ←
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 self.did served
  if b
  then ok (core.result.Result.Ok self)
  else ok (core.result.Result.Err pingo.Abort.Refused)

/-- [glaze_helped::keygen::{glaze_helped::keygen::Setup}::deal]: loop body 1:
    Source: 'glaze/helped/src/keygen.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.keygen.Setup.deal_loop0_loop0.body
  (i : Std.Usize) (holders : alloc.vec.Vec Std.U64) (m : Std.Usize)
  (dealer : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some j =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64)
        holders m
    let i2 ← i1 >>> j
    let i3 ← lift (UScalar.cast .Usize i2)
    let i4 ← lift (i3 &&& 1#usize)
    let i5 ← dealer * i
    let i6 ← i5 + j
    let (i7, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        v i6
    let i8 ← i7 + i4
    let v1 := index_mut_back i8
    ok (cont (iter1, v1))

/-- [glaze_helped::keygen::{glaze_helped::keygen::Setup}::deal]: loop 1:
    Source: 'glaze/helped/src/keygen.rs' -/
@[rust_loop]
def _root_.glaze_helped.keygen.Setup.deal_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (v : alloc.vec.Vec Std.Usize) (holders : alloc.vec.Vec Std.U64)
  (m : Std.Usize) (dealer : Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, v1) => keygen.Setup.deal_loop0_loop0.body i holders m dealer
      iter1 v1)
    (iter, v)

/-- [glaze_helped::keygen::{glaze_helped::keygen::Setup}::deal]: loop body 0:
    Source: 'glaze/helped/src/keygen.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.keygen.Setup.deal_loop0.body
  (i : Std.Usize) (holders : alloc.vec.Vec Std.U64) (g : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (val : alloc.vec.Vec (Std.U64 × Std.Usize)) (v : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Std.U64 × Std.Usize)) × (alloc.vec.Vec Std.Usize)) ((alloc.vec.Vec
    (Std.U64 × Std.Usize)) × (alloc.vec.Vec Std.Usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (val, v))
  | some m =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64)
        holders m
    let i2 ← m % g
    let dealer ← rows.member i1 i2
    let v1 ←
      keygen.Setup.deal_loop0_loop0 { start := 0#usize, «end» := i } i v
        holders m dealer
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64)
        holders m
    let v2 ← alloc.vec.Vec.push val (i3, dealer)
    ok (cont (iter1, v2, v1))

/-- [glaze_helped::keygen::{glaze_helped::keygen::Setup}::deal]: loop 0:
    Source: 'glaze/helped/src/keygen.rs' -/
@[rust_loop]
def _root_.glaze_helped.keygen.Setup.deal_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (val : alloc.vec.Vec (Std.U64 × Std.Usize)) (v : alloc.vec.Vec Std.Usize)
  (holders : alloc.vec.Vec Std.U64) (g : Std.Usize) :
  Result ((alloc.vec.Vec (Std.U64 × Std.Usize)) × (alloc.vec.Vec Std.Usize))
  := do
  loop
    (fun (iter1, val1, v1) => keygen.Setup.deal_loop0.body i holders g iter1
      val1 v1)
    (iter, val, v)

/-- [glaze_helped::keygen::{glaze_helped::keygen::Setup}::deal]:
    Source: 'glaze/helped/src/keygen.rs' -/
def _root_.glaze_helped.keygen.Setup.deal
  (self : keygen.Setup) :
  Result (core.result.Result keygen.Setup pingo.Abort)
  := do
  let r ← rows.Plan.seeded self.plan
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let g ← rows.Plan.level self.plan
    let i := alloc.vec.Vec.len val
    let r1 ← pingo.memory.space (Std.U64 × Std.Usize) i
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let i1 := alloc.vec.Vec.len val
      let (v, v1) ←
        keygen.Setup.deal_loop0 { start := 0#usize, «end» := i1 } self.n val1
          self.counts val g
      ok (core.result.Result.Ok { self with seeds := v, counts := v1 })
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        keygen.Setup (core.convert.FromSame pingo.Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      keygen.Setup (core.convert.FromSame pingo.Abort) residual

/-- [glaze_helped::keygen::{glaze_helped::keygen::Setup}::parcel]:
    Source: 'glaze/helped/src/keygen.rs' -/
def _root_.glaze_helped.keygen.Setup.parcel
  (self : keygen.Setup) (i : Std.Usize) (j : Std.Usize) :
  Result Std.Usize
  := do
  let i1 ← i * self.n
  let i2 ← i1 + j
  let i3 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
      self.counts i2
  let i4 ← 32#usize * i3
  let i5 ← pingo.ext.KEM + i4
  i5 + 32#usize

/-- [glaze_helped::keygen::{glaze_helped::keygen::Setup}::first]: loop body 0:
    Source: 'glaze/helped/src/keygen.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.keygen.Setup.first_loop.body
  (p : rows.Plan) (i : Std.Usize) (a : Array Std.U8 64#usize)
  (v : alloc.vec.Vec Std.U8) (v1 : alloc.vec.Vec (Std.U64 × Std.Usize))
  (v2 : alloc.vec.Vec Std.Usize) (i1 : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (len : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done len)
  | some j =>
    if j != i1
    then
      let i2 ←
        keygen.Setup.parcel
          { plan := p, n := i, did := a, keys := v, seeds := v1, counts := v2 }
          i1 j
      let len1 ← len + i2
      ok (cont (iter1, len1))
    else ok (cont (iter1, len))

/-- [glaze_helped::keygen::{glaze_helped::keygen::Setup}::first]: loop 0:
    Source: 'glaze/helped/src/keygen.rs' -/
@[rust_loop]
def _root_.glaze_helped.keygen.Setup.first_loop
  (iter : core.ops.range.Range Std.Usize) (p : rows.Plan) (i : Std.Usize)
  (a : Array Std.U8 64#usize) (v : alloc.vec.Vec Std.U8)
  (v1 : alloc.vec.Vec (Std.U64 × Std.Usize)) (v2 : alloc.vec.Vec Std.Usize)
  (i1 : Std.Usize) (len : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, len1) => keygen.Setup.first_loop.body p i a v v1 v2 i1 iter1
      len1)
    (iter, len)

/-- [glaze_helped::keygen::{glaze_helped::keygen::Setup}::first]:
    Source: 'glaze/helped/src/keygen.rs' -/
@[reducible]
def _root_.glaze_helped.keygen.Setup.first
  (self : keygen.Setup) (i : Std.Usize) : Result Std.Usize := do
  keygen.Setup.first_loop { start := 0#usize, «end» := self.n } self.plan
    self.n self.did self.keys self.seeds self.counts i 64#usize

/-- [glaze_helped::keygen::{glaze_helped::keygen::Setup}::certified]: loop body 0:
    Source: 'glaze/helped/src/keygen.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.keygen.Setup.certified_loop.body
  (p : rows.Plan) (i : Std.Usize) (a : Array Std.U8 64#usize)
  (v : alloc.vec.Vec Std.U8) (v1 : alloc.vec.Vec (Std.U64 × Std.Usize))
  (v2 : alloc.vec.Vec Std.Usize) (kid : Array Std.U8 64#usize)
  (certificate : Slice Std.U8) (iter : core.ops.range.Range Std.Usize) :
  Result (ControlFlow (core.ops.range.Range Std.Usize) (core.result.Result Unit
    pingo.Abort))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok ()))
  | some j =>
    let i1 ← pingo.ext.SIGNATURE * j
    let i2 ← j + 1#usize
    let i3 ← pingo.ext.SIGNATURE * i2
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) certificate { start := i1, «end» := i3 }
    let b ←
      keygen.Setup.certifier
        { plan := p, n := i, did := a, keys := v, seeds := v1, counts := v2 }
        kid j s
    if b
    then ok (cont iter1)
    else ok (done (core.result.Result.Err pingo.Abort.Test))

/-- [glaze_helped::keygen::{glaze_helped::keygen::Setup}::certified]: loop 0:
    Source: 'glaze/helped/src/keygen.rs' -/
@[rust_loop]
def _root_.glaze_helped.keygen.Setup.certified_loop
  (iter : core.ops.range.Range Std.Usize) (p : rows.Plan) (i : Std.Usize)
  (a : Array Std.U8 64#usize) (v : alloc.vec.Vec Std.U8)
  (v1 : alloc.vec.Vec (Std.U64 × Std.Usize)) (v2 : alloc.vec.Vec Std.Usize)
  (kid : Array Std.U8 64#usize) (certificate : Slice Std.U8) :
  Result (core.result.Result Unit pingo.Abort)
  := do
  loop
    (fun iter1 => keygen.Setup.certified_loop.body p i a v v1 v2 kid
      certificate iter1)
    iter

/-- [glaze_helped::keygen::{glaze_helped::keygen::Setup}::certified]:
    Source: 'glaze/helped/src/keygen.rs' -/
def _root_.glaze_helped.keygen.Setup.certified
  (self : keygen.Setup) (kid : Array Std.U8 64#usize)
  (certificate : Slice Std.U8) :
  Result (core.result.Result Unit pingo.Abort)
  := do
  let i := Slice.len certificate
  let i1 ← pingo.ext.SIGNATURE * self.n
  if i != i1
  then ok (core.result.Result.Err pingo.Abort.Malformed)
  else
    keygen.Setup.certified_loop { start := 0#usize, «end» := self.n } 
      self.plan self.n self.did self.keys self.seeds self.counts kid
      certificate

/-- [glaze_helped::keygen::verify]:
    Source: 'glaze/helped/src/keygen.rs' -/
def _root_.glaze_helped.keygen.verify
  (description : Slice Std.U8) (kid : Array Std.U8 64#usize)
  (record : Slice Std.U8) (certificate : Slice Std.U8) :
  Result (core.result.Result key.Group pingo.Abort)
  := do
  let a ← pingo.key.kid record
  let b ← core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 a kid
  if b
  then ok (core.result.Result.Err pingo.Abort.Refused)
  else
    let r ← keygen.Setup.read description
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let i := Slice.len record
      let r1 ← rows.Plan.impl.row val.plan
      let i1 ← key.record_len r1
      if i != i1
      then ok (core.result.Result.Err pingo.Abort.Malformed)
      else
        let r2 ← keygen.Setup.certified val kid certificate
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r2
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          key.Group.read val.plan val.did record
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            key.Group (core.convert.FromSame pingo.Abort) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        key.Group (core.convert.FromSame pingo.Abort) residual

/-- [glaze_helped::keygen::tag]:
    Source: 'glaze/helped/src/keygen.rs' -/
def _root_.glaze_helped.keygen.tag
  (kid : Array Std.U8 64#usize) (i : Std.Usize) (seeds : Slice Std.U8) :
  Result (zeroize.Zeroizing (Array Std.U8 32#usize))
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 15#usize [
        112#u8, 105#u8, 110#u8, 103#u8, 111#u8, 47#u8, 107#u8, 101#u8, 121#u8,
        45#u8, 115#u8, 116#u8, 111#u8, 114#u8, 101#u8
        ]))
  let s1 ← lift (Array.to_slice kid)
  let a ← keygen.number i
  let s2 ← lift (Array.to_slice a)
  let s3 ← lift (Array.to_slice (Array.make 3#usize [ s1, s2, seeds ]))
  let x ← keygen.hash s s3
  keygen.secret 32#usize x

/-- [glaze_helped::keygen::record_of]:
    Source: 'glaze/helped/src/keygen.rs' -/
def _root_.glaze_helped.keygen.record_of
  (description : Slice Std.U8) :
  Result (core.result.Result Std.Usize pingo.Abort)
  := do
  let r ← pingo.wire.Reader.new description
  let (r1, _) ← rows.Plan.read r
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let r2 ← rows.Plan.impl.row val
    let i ← key.record_len r2
    ok (core.result.Result.Ok i)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      Std.Usize (core.convert.FromSame pingo.Abort) residual

/-- [glaze_helped::keygen::load]:
    Source: 'glaze/helped/src/keygen.rs' -/
def _root_.glaze_helped.keygen.load
  (description : Slice Std.U8) (filed : ((Array Std.U8 64#usize) × Std.Usize))
  (stored : Slice Std.U8) (certificate : Slice Std.U8) :
  Result (core.result.Result key.Store pingo.Abort)
  := do
  let (a, i) := filed
  let r ← keygen.record_of description
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let r1 ← pingo.wire.Reader.new stored
    let (r2, r3) ← pingo.wire.Reader.number r1
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r2
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let (r4, r5) ← pingo.wire.Reader.take r3 val
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r4
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        let i1 := Slice.len stored
        let i2 ← 2#usize + val
        let i3 ← i2 + 32#usize
        let i4 ← lift (core.num.Usize.saturating_sub i1 i3)
        let (r6, r7) ← pingo.wire.Reader.take r5 i4
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r6
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue val3 =>
          if val1 != i
          then ok (core.result.Result.Err pingo.Abort.Refused)
          else
            let r8 ← keygen.verify description a val2 certificate
            let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r8
            match cf4 with
            | core.ops.control_flow.ControlFlow.Continue val4 =>
              let z ← keygen.tag val4.kid val1 val3
              let a1 ←
                zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                  (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
                  U8.Insts.ZeroizeDefaultIsZeroes)) z
              let s ←
                core.array.Array.index (core.ops.index.IndexSlice
                  (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a1 ()
              let (r9, _) ← pingo.wire.Reader.take r7 32#usize
              let cf5 ← core.result.Result.Insts.CoreOpsTry.branch r9
              match cf5 with
              | core.ops.control_flow.ControlFlow.Continue val5 =>
                let b ← keygen.same s val5
                if b
                then
                  let a2 ← alloc.sync.Arc.new val4
                  let r10 ← pingo.memory.copy val3
                  let cf6 ← core.result.Result.Insts.CoreOpsTry.branch r10
                  match cf6 with
                  | core.ops.control_flow.ControlFlow.Continue val6 =>
                    key.Store.new a2 val1 val6
                  | core.ops.control_flow.ControlFlow.Break residual =>
                    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                      key.Store (core.convert.FromSame pingo.Abort) residual
                else ok (core.result.Result.Err pingo.Abort.Test)
              | core.ops.control_flow.ControlFlow.Break residual =>
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  key.Store (core.convert.FromSame pingo.Abort) residual
            | core.ops.control_flow.ControlFlow.Break residual =>
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                key.Store (core.convert.FromSame pingo.Abort) residual
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            key.Store (core.convert.FromSame pingo.Abort) residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          key.Store (core.convert.FromSame pingo.Abort) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        key.Store (core.convert.FromSame pingo.Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      key.Store (core.convert.FromSame pingo.Abort) residual

/-- [glaze_helped::keygen::named]:
    Source: 'glaze/helped/src/keygen.rs' -/
def _root_.glaze_helped.keygen.named
  (description : Slice Std.U8) (stored : Slice Std.U8) :
  Result (core.result.Result (Std.Usize × (Array Std.U8 64#usize) ×
    (alloc.vec.Vec Std.U8)) pingo.Abort)
  := do
  let r ← keygen.record_of description
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let r1 ← pingo.wire.Reader.new stored
    let (r2, r3) ← pingo.wire.Reader.number r1
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r2
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let (r4, _) ← pingo.wire.Reader.take r3 val
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r4
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        let a ← pingo.key.kid val2
        let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 val2
        ok (core.result.Result.Ok (val1, a, v))
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (Std.Usize × (Array Std.U8 64#usize) × (alloc.vec.Vec Std.U8))
          (core.convert.FromSame pingo.Abort) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (Std.Usize × (Array Std.U8 64#usize) × (alloc.vec.Vec Std.U8))
        (core.convert.FromSame pingo.Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (Std.Usize × (Array Std.U8 64#usize) × (alloc.vec.Vec Std.U8))
      (core.convert.FromSame pingo.Abort) residual

/-- [glaze_helped::keygen::unpad]: loop body 1:
    Source: 'glaze/helped/src/keygen.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.keygen.unpad_loop0_loop0.body
  (sealed : Slice Std.U8) («at» : Std.Usize) (m : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (pad : mldsa.keccak.Stream)
  (seeds : Slice Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × mldsa.keccak.Stream ×
    (Slice Std.U8)) (mldsa.keccak.Stream × (Slice Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (pad, seeds))
  | some b =>
    let i ← «at» + b
    let i1 ← Slice.index_usize sealed i
    let (i2, pad1) ← mldsa.keccak.Stream.byte pad
    let i3 ← 32#usize * m
    let i4 ← i3 + b
    let i5 ← lift (i1 ^^^ i2)
    let s ← Slice.update seeds i4 i5
    ok (cont (iter1, pad1, s))

/-- [glaze_helped::keygen::unpad]: loop 1:
    Source: 'glaze/helped/src/keygen.rs' -/
@[rust_loop]
def _root_.glaze_helped.keygen.unpad_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (sealed : Slice Std.U8)
  (pad : mldsa.keccak.Stream) (seeds : Slice Std.U8) («at» : Std.Usize)
  (m : Std.Usize) :
  Result (mldsa.keccak.Stream × (Slice Std.U8))
  := do
  loop
    (fun (iter1, pad1, seeds1) => keygen.unpad_loop0_loop0.body sealed «at» m
      iter1 pad1 seeds1)
    (iter, pad, seeds)

/-- [glaze_helped::keygen::unpad]: loop body 0:
    Source: 'glaze/helped/src/keygen.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.keygen.unpad_loop0.body
  (dealers : Slice Std.Usize) (j : Std.Usize) (sealed : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize) (pad : mldsa.keccak.Stream)
  (seeds : Slice Std.U8) («at» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × mldsa.keccak.Stream ×
    (Slice Std.U8) × Std.Usize) (mldsa.keccak.Stream × (Slice Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (pad, seeds))
  | some m =>
    let i ← Slice.index_usize dealers m
    if i = j
    then
      let (pad1, seeds1) ←
        keygen.unpad_loop0_loop0 { start := 0#usize, «end» := 32#usize } sealed
          pad seeds «at» m
      let at1 ← «at» + 32#usize
      ok (cont (iter1, pad1, seeds1, at1))
    else ok (cont (iter1, pad, seeds, «at»))

/-- [glaze_helped::keygen::unpad]: loop 0:
    Source: 'glaze/helped/src/keygen.rs' -/
@[rust_loop]
def _root_.glaze_helped.keygen.unpad_loop0
  (iter : core.ops.range.Range Std.Usize) (dealers : Slice Std.Usize)
  (j : Std.Usize) (sealed : Slice Std.U8) (pad : mldsa.keccak.Stream)
  (seeds : Slice Std.U8) («at» : Std.Usize) :
  Result (mldsa.keccak.Stream × (Slice Std.U8))
  := do
  loop
    (fun (iter1, pad1, seeds1, at1) => keygen.unpad_loop0.body dealers j sealed
      iter1 pad1 seeds1 at1)
    (iter, pad, seeds, «at»)

/-- [glaze_helped::keygen::unpad]:
    Source: 'glaze/helped/src/keygen.rs' -/
def _root_.glaze_helped.keygen.unpad
  (dealers : Slice Std.Usize) (j : Std.Usize) (sealed : Slice Std.U8)
  (pad : mldsa.keccak.Stream) (seeds : Slice Std.U8) :
  Result (mldsa.keccak.Stream × (Slice Std.U8))
  := do
  let i := Slice.len dealers
  keygen.unpad_loop0 { start := 0#usize, «end» := i } dealers j sealed pad
    seeds 0#usize

/-- [glaze_helped::keygen::sealing]:
    Source: 'glaze/helped/src/keygen.rs' -/
def _root_.glaze_helped.keygen.sealing
  (sid : Array Std.U8 64#usize) (j : Std.Usize) (sd : Slice Std.U8) :
  Result mldsa.keccak.Stream
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 16#usize [
        112#u8, 105#u8, 110#u8, 103#u8, 111#u8, 47#u8, 107#u8, 101#u8, 121#u8,
        45#u8, 99#u8, 111#u8, 109#u8, 109#u8, 105#u8, 116#u8
        ]))
  let s1 ← lift (Array.to_slice sid)
  let a ← keygen.number j
  let s2 ← lift (Array.to_slice a)
  let s3 ← lift (Array.to_slice (Array.make 3#usize [ s1, s2, sd ]))
  let x ← keygen.hash s s3
  mldsa.keccak.Xof.finish x

/-- [glaze_helped::keygen::cover]: loop body 0:
    Source: 'glaze/helped/src/keygen.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.keygen.cover_loop.body
  (iter : core.ops.range.Range Std.Usize) (pad : mldsa.keccak.Stream)
  (x : Slice Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × mldsa.keccak.Stream ×
    (Slice Std.U8)) (mldsa.keccak.Stream × (Slice Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (pad, x))
  | some b =>
    let (i, pad1) ← mldsa.keccak.Stream.byte pad
    let i1 ← Slice.index_usize x b
    let i2 ← lift (i1 ^^^ i)
    let s ← Slice.update x b i2
    ok (cont (iter1, pad1, s))

/-- [glaze_helped::keygen::cover]: loop 0:
    Source: 'glaze/helped/src/keygen.rs' -/
@[rust_loop]
def _root_.glaze_helped.keygen.cover_loop
  (iter : core.ops.range.Range Std.Usize) (pad : mldsa.keccak.Stream)
  (x : Slice Std.U8) :
  Result (mldsa.keccak.Stream × (Slice Std.U8))
  := do
  loop
    (fun (iter1, pad1, x1) => keygen.cover_loop.body iter1 pad1 x1)
    (iter, pad, x)

/-- [glaze_helped::keygen::cover]:
    Source: 'glaze/helped/src/keygen.rs' -/
def _root_.glaze_helped.keygen.cover
  (pad : mldsa.keccak.Stream) (x : Slice Std.U8) :
  Result (mldsa.keccak.Stream × (Slice Std.U8))
  := do
  let i := Slice.len x
  keygen.cover_loop { start := 0#usize, «end» := i } pad x

/-- [glaze_helped::keygen::add_steps]: loop body 0:
    Source: 'glaze/helped/src/keygen.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.keygen.add_steps_loop.body
  (part : Slice Std.U32) (iter : core.ops.range.Range Std.Usize)
  (steps : Slice Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U32))
    (Slice Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done steps)
  | some c =>
    let i ← Slice.index_usize steps c
    let i1 ← Slice.index_usize part c
    let i2 ← i + i1
    let i3 ← 1#u32 <<< pingo.ramp.GRID
    let i4 ← i3 - 1#u32
    let i5 ← lift (i2 &&& i4)
    let s ← Slice.update steps c i5
    ok (cont (iter1, s))

/-- [glaze_helped::keygen::add_steps]: loop 0:
    Source: 'glaze/helped/src/keygen.rs' -/
@[rust_loop]
def _root_.glaze_helped.keygen.add_steps_loop
  (iter : core.ops.range.Range Std.Usize) (steps : Slice Std.U32)
  (part : Slice Std.U32) :
  Result (Slice Std.U32)
  := do
  loop
    (fun (iter1, steps1) => keygen.add_steps_loop.body part iter1 steps1)
    (iter, steps)

/-- [glaze_helped::keygen::add_steps]:
    Source: 'glaze/helped/src/keygen.rs' -/
def _root_.glaze_helped.keygen.add_steps
  (steps : Slice Std.U32) (part : Slice Std.U32) : Result (Slice Std.U32) := do
  let i := Slice.len steps
  keygen.add_steps_loop { start := 0#usize, «end» := i } steps part

/-- [glaze_helped::keygen::add_rows]: loop body 0:
    Source: 'glaze/helped/src/keygen.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.keygen.add_rows_loop.body
  (image : Slice (Array Std.U32 256#usize))
  (iter : core.ops.range.Range Std.Usize) (t : Slice (Array Std.U32 256#usize))
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array Std.U32
    256#usize))) (Slice (Array Std.U32 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done t)
  | some l =>
    let (a, index_mut_back) ← Slice.index_mut_usize t l
    let a1 ← Slice.index_usize image l
    let a2 ← mldsa.ring.add_assign a a1
    let s := index_mut_back a2
    ok (cont (iter1, s))

/-- [glaze_helped::keygen::add_rows]: loop 0:
    Source: 'glaze/helped/src/keygen.rs' -/
@[rust_loop]
def _root_.glaze_helped.keygen.add_rows_loop
  (iter : core.ops.range.Range Std.Usize) (t : Slice (Array Std.U32 256#usize))
  (image : Slice (Array Std.U32 256#usize)) :
  Result (Slice (Array Std.U32 256#usize))
  := do
  loop
    (fun (iter1, t1) => keygen.add_rows_loop.body image iter1 t1)
    (iter, t)

/-- [glaze_helped::keygen::add_rows]:
    Source: 'glaze/helped/src/keygen.rs' -/
def _root_.glaze_helped.keygen.add_rows
  (t : Slice (Array Std.U32 256#usize))
  (image : Slice (Array Std.U32 256#usize)) :
  Result (Slice (Array Std.U32 256#usize))
  := do
  let i ← pingo.params.K
  keygen.add_rows_loop { start := 0#usize, «end» := i } t image

/-- [glaze_helped::keygen::{glaze_helped::keygen::KeyGen}::draw]:
    Source: 'glaze/helped/src/keygen.rs' -/
def _root_.glaze_helped.keygen.KeyGen.draw
  (N : Std.Usize) (self : keygen.KeyGen) (what : Std.U8) (x : Std.Usize) :
  Result (zeroize.Zeroizing (Array Std.U8 N))
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 14#usize [
        112#u8, 105#u8, 110#u8, 103#u8, 111#u8, 47#u8, 107#u8, 101#u8, 121#u8,
        45#u8, 100#u8, 114#u8, 97#u8, 119#u8
        ]))
  let a ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (Array.Insts.ZeroizeZeroize
      64#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
      self.run
  let s1 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a ()
  let s2 ← lift (Array.to_slice (Array.make 1#usize [ what ]))
  let i ← lift (UScalar.cast .U32 x)
  let a1 ← lift (core.num.U32.to_le_bytes i)
  let s3 ← lift (Array.to_slice a1)
  let s4 ← lift (Array.to_slice (Array.make 3#usize [ s1, s2, s3 ]))
  let x1 ← keygen.hash s s4
  keygen.secret N x1

/-- [glaze_helped::keygen::{glaze_helped::keygen::KeyGen}::draw_on]:
    Source: 'glaze/helped/src/keygen.rs' -/
def _root_.glaze_helped.keygen.KeyGen.draw_on
  (N : Std.Usize) (self : keygen.KeyGen) (what : Std.U8)
  (x : Array Std.U8 64#usize) :
  Result (zeroize.Zeroizing (Array Std.U8 N))
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 14#usize [
        112#u8, 105#u8, 110#u8, 103#u8, 111#u8, 47#u8, 107#u8, 101#u8, 121#u8,
        45#u8, 100#u8, 114#u8, 97#u8, 119#u8
        ]))
  let a ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (Array.Insts.ZeroizeZeroize
      64#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
      self.run
  let s1 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a ()
  let s2 ← lift (Array.to_slice (Array.make 1#usize [ what ]))
  let s3 ← lift (Array.to_slice x)
  let s4 ← lift (Array.to_slice (Array.make 3#usize [ s1, s2, s3 ]))
  let x1 ← keygen.hash s s4
  keygen.secret N x1

/-- [glaze_helped::keygen::{glaze_helped::keygen::KeyGen}::others]: loop body 0:
    Source: 'glaze/helped/src/keygen.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.keygen.KeyGen.others_loop.body
  (i : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    if j != i
    then let out1 ← alloc.vec.Vec.push out j
         ok (cont (iter1, out1))
    else ok (cont (iter1, out))

/-- [glaze_helped::keygen::{glaze_helped::keygen::KeyGen}::others]: loop 0:
    Source: 'glaze/helped/src/keygen.rs' -/
@[rust_loop]
def _root_.glaze_helped.keygen.KeyGen.others_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (out : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, out1) => keygen.KeyGen.others_loop.body i iter1 out1)
    (iter, out)

/-- [glaze_helped::keygen::{glaze_helped::keygen::KeyGen}::others]:
    Source: 'glaze/helped/src/keygen.rs' -/
def _root_.glaze_helped.keygen.KeyGen.others
  (self : keygen.KeyGen) : Result (alloc.vec.Vec Std.Usize) := do
  let out := alloc.vec.Vec.with_capacity Std.Usize self.s.n
  keygen.KeyGen.others_loop { start := 0#usize, «end» := self.s.n } self.i out

/-- [glaze_helped::keygen::{glaze_helped::keygen::KeyGen}::keyed]:
    Source: 'glaze/helped/src/keygen.rs' -/
def _root_.glaze_helped.keygen.KeyGen.keyed
  (label : Slice Std.U8) («name» : Array Std.U8 64#usize) («from» : Std.Usize)
  («to» : Std.Usize) (more : Slice Std.U8) (ct1 : Slice Std.U8)
  (ss : Array Std.U8 32#usize) :
  Result mldsa.keccak.Xof
  := do
  let s ← lift (Array.to_slice «name»)
  let a ← keygen.number «from»
  let s1 ← lift (Array.to_slice a)
  let a1 ← keygen.number «to»
  let s2 ← lift (Array.to_slice a1)
  let s3 ← lift (Array.to_slice ss)
  let s4 ←
    lift (Array.to_slice (Array.make 6#usize [ s, s1, s2, more, ct1, s3 ]))
  keygen.hash label s4

/-- [glaze_helped::keygen::{glaze_helped::keygen::KeyGen}::pair_root]:
    Source: 'glaze/helped/src/keygen.rs' -/
def _root_.glaze_helped.keygen.KeyGen.pair_root
  (self : keygen.KeyGen) (j : Std.Usize) :
  Result (zeroize.Zeroizing (Array Std.U8 64#usize))
  := do
  let i ← 1#u64 <<< self.i
  let i1 ← 1#u64 <<< j
  let i2 ← lift (i ||| i1)
  let s := alloc.vec.Vec.deref self.held
  let v ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) self.seeds
  let s1 := alloc.vec.Vec.deref v
  pieces.root self.sid i2 s s1

/-- [glaze_helped::keygen::{glaze_helped::keygen::KeyGen}::begin]: loop body 0:
    Source: 'glaze/helped/src/keygen.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.keygen.KeyGen.begin_loop0.body
  (v : alloc.vec.Vec (Std.U64 × Std.Usize)) (i : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (held : alloc.vec.Vec Std.U64)
  (dealers : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64) × (alloc.vec.Vec Std.Usize)) ((alloc.vec.Vec Std.U64) ×
    (alloc.vec.Vec Std.Usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (held, dealers))
  | some m =>
    let (i1, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.U64 ×
        Std.Usize)) v m
    let i2 ← i1 >>> i
    let i3 ← lift (i2 &&& 1#u64)
    if i3 = 1#u64
    then
      let (i4, _) ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.U64 ×
          Std.Usize)) v m
      let held1 ← alloc.vec.Vec.push held i4
      let (_, i5) ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.U64 ×
          Std.Usize)) v m
      let dealers1 ← alloc.vec.Vec.push dealers i5
      ok (cont (iter1, held1, dealers1))
    else ok (cont (iter1, held, dealers))

/-- [glaze_helped::keygen::{glaze_helped::keygen::KeyGen}::begin]: loop 0:
    Source: 'glaze/helped/src/keygen.rs' -/
@[rust_loop]
def _root_.glaze_helped.keygen.KeyGen.begin_loop0
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Std.U64 × Std.Usize)) (i : Std.Usize)
  (held : alloc.vec.Vec Std.U64) (dealers : alloc.vec.Vec Std.Usize) :
  Result ((alloc.vec.Vec Std.U64) × (alloc.vec.Vec Std.Usize))
  := do
  loop
    (fun (iter1, held1, dealers1) => keygen.KeyGen.begin_loop0.body v i iter1
      held1 dealers1)
    (iter, held, dealers)

/-- [glaze_helped::keygen::{glaze_helped::keygen::KeyGen}::begin]: loop body 1:
    Source: 'glaze/helped/src/keygen.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.keygen.KeyGen.begin_loop1.body
  (i : Std.Usize) (p : rows.Plan) (i1 : Std.Usize) (a : Array Std.U8 64#usize)
  (v : alloc.vec.Vec Std.U8) (v1 : alloc.vec.Vec (Std.U64 × Std.Usize))
  (v2 : alloc.vec.Vec Std.Usize)
  (z : zeroize.Zeroizing (Array Std.U8 64#usize))
  (z1 : zeroize.Zeroizing (Array Std.U8 64#usize))
  (held : alloc.vec.Vec Std.U64) (dealers : alloc.vec.Vec Std.Usize)
  (v3 : alloc.vec.Vec ((alloc.vec.Vec Std.U8) × (zeroize.Zeroizing (Array
  Std.U8 32#usize)))) (a1 : Array Std.U8 64#usize) (v4 : alloc.vec.Vec Std.U8)
  (a2 : Array Std.U8 64#usize) (a3 : Array Std.U8 64#usize)
  (a4 : Array Std.U8 32#usize) (z2 : zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  (z3 : zeroize.Zeroizing (Array Std.U8 64#usize))
  (iter : core.ops.range.Range Std.Usize)
  (val : zeroize.Zeroizing (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec Std.U8))) (zeroize.Zeroizing (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done val)
  | some m =>
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        dealers m
    if i2 = i
    then
      let drawn ←
        keygen.KeyGen.draw 32#usize
          {
            s :=
              {
                plan := p,
                n := i1,
                did := a,
                keys := v,
                seeds := v1,
                counts := v2
              },
            i,
            round := 1#u8,
            lasting := z,
            run := z1,
            held,
            dealers,
            seeds := val,
            sent := v3,
            own := a1,
            listed := v4,
            sid := a2,
            salt := a3,
            rho := a4,
            part := z2,
            sd := z3
          } 1#u8 m
      let (v5, deref_mut_back) ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes)) val
      let i3 ← 32#usize * m
      let i4 ← 32#usize * m
      let i5 ← i4 + 32#usize
      let (s, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
          Std.U8) v5 { start := i3, «end» := i5 }
      let a5 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes)) drawn
      let s1 ←
        core.array.Array.index (core.ops.index.IndexSlice
          (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a5 ()
      let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
      let v6 := index_mut_back s2
      let val1 := deref_mut_back v6
      ok (cont (iter1, val1))
    else ok (cont (iter1, val))

/-- [glaze_helped::keygen::{glaze_helped::keygen::KeyGen}::begin]: loop 1:
    Source: 'glaze/helped/src/keygen.rs' -/
@[rust_loop]
def _root_.glaze_helped.keygen.KeyGen.begin_loop1
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (p : rows.Plan)
  (i1 : Std.Usize) (a : Array Std.U8 64#usize) (v : alloc.vec.Vec Std.U8)
  (v1 : alloc.vec.Vec (Std.U64 × Std.Usize)) (v2 : alloc.vec.Vec Std.Usize)
  (z : zeroize.Zeroizing (Array Std.U8 64#usize))
  (z1 : zeroize.Zeroizing (Array Std.U8 64#usize))
  (held : alloc.vec.Vec Std.U64) (dealers : alloc.vec.Vec Std.Usize)
  (val : zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  (v3 : alloc.vec.Vec ((alloc.vec.Vec Std.U8) × (zeroize.Zeroizing (Array
  Std.U8 32#usize)))) (a1 : Array Std.U8 64#usize) (v4 : alloc.vec.Vec Std.U8)
  (a2 : Array Std.U8 64#usize) (a3 : Array Std.U8 64#usize)
  (a4 : Array Std.U8 32#usize) (z2 : zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  (z3 : zeroize.Zeroizing (Array Std.U8 64#usize)) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, val1) => keygen.KeyGen.begin_loop1.body i p i1 a v v1 v2 z z1
      held dealers v3 a1 v4 a2 a3 a4 z2 z3 iter1 val1)
    (iter, val)

/-- [glaze_helped::keygen::{glaze_helped::keygen::KeyGen}::begin]: loop body 4:
    Source: 'glaze/helped/src/keygen.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.keygen.KeyGen.begin_loop2_loop0_loop0.body
  (z : zeroize.Zeroizing (alloc.vec.Vec Std.U8)) (m : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8)
  (pad : mldsa.keccak.Stream) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8) × mldsa.keccak.Stream) ((alloc.vec.Vec Std.U8) ×
    mldsa.keccak.Stream))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, pad))
  | some b =>
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) z
    let i ← 32#usize * m
    let i1 ← i + b
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) v i1
    let (i3, pad1) ← mldsa.keccak.Stream.byte pad
    let i4 ← lift (i2 ^^^ i3)
    let out1 ← alloc.vec.Vec.push out i4
    ok (cont (iter1, out1, pad1))

/-- [glaze_helped::keygen::{glaze_helped::keygen::KeyGen}::begin]: loop 4:
    Source: 'glaze/helped/src/keygen.rs' -/
@[rust_loop]
def _root_.glaze_helped.keygen.KeyGen.begin_loop2_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8)
  (z : zeroize.Zeroizing (alloc.vec.Vec Std.U8)) (pad : mldsa.keccak.Stream)
  (m : Std.Usize) :
  Result ((alloc.vec.Vec Std.U8) × mldsa.keccak.Stream)
  := do
  loop
    (fun (iter1, out1, pad1) => keygen.KeyGen.begin_loop2_loop0_loop0.body z m
      iter1 out1 pad1)
    (iter, out, pad)

/-- [glaze_helped::keygen::{glaze_helped::keygen::KeyGen}::begin]: loop body 3:
    Source: 'glaze/helped/src/keygen.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.keygen.KeyGen.begin_loop2_loop0.body
  (i : Std.Usize) (v : alloc.vec.Vec Std.U64) (v1 : alloc.vec.Vec Std.Usize)
  (z : zeroize.Zeroizing (alloc.vec.Vec Std.U8)) (j : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8)
  (pad : mldsa.keccak.Stream) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8) × mldsa.keccak.Stream) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some m =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v1
        m
    if i1 = i
    then
      let i2 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) v m
      let i3 ← i2 >>> j
      let i4 ← lift (i3 &&& 1#u64)
      if i4 = 1#u64
      then
        let (out1, pad1) ←
          keygen.KeyGen.begin_loop2_loop0_loop0
            { start := 0#usize, «end» := 32#usize } out z pad m
        ok (cont (iter1, out1, pad1))
      else ok (cont (iter1, out, pad))
    else ok (cont (iter1, out, pad))

/-- [glaze_helped::keygen::{glaze_helped::keygen::KeyGen}::begin]: loop 3:
    Source: 'glaze/helped/src/keygen.rs' -/
@[rust_loop]
def _root_.glaze_helped.keygen.KeyGen.begin_loop2_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (out : alloc.vec.Vec Std.U8) (v : alloc.vec.Vec Std.U64)
  (v1 : alloc.vec.Vec Std.Usize) (z : zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  (j : Std.Usize) (pad : mldsa.keccak.Stream) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1, pad1) => keygen.KeyGen.begin_loop2_loop0.body i v v1 z j
      iter1 out1 pad1)
    (iter, out, pad)

/-- [glaze_helped::keygen::{glaze_helped::keygen::KeyGen}::begin]: loop body 2:
    Source: 'glaze/helped/src/keygen.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.keygen.KeyGen.begin_loop2.body
  (i : Std.Usize) (p : rows.Plan) (i1 : Std.Usize) (a : Array Std.U8 64#usize)
  (v : alloc.vec.Vec Std.U8) (v1 : alloc.vec.Vec (Std.U64 × Std.Usize))
  (v2 : alloc.vec.Vec Std.Usize)
  (z : zeroize.Zeroizing (Array Std.U8 64#usize))
  (z1 : zeroize.Zeroizing (Array Std.U8 64#usize)) (v3 : alloc.vec.Vec Std.U64)
  (v4 : alloc.vec.Vec Std.Usize)
  (z2 : zeroize.Zeroizing (alloc.vec.Vec Std.U8)) (a1 : Array Std.U8 64#usize)
  (v5 : alloc.vec.Vec Std.U8) (a2 : Array Std.U8 64#usize)
  (a3 : Array Std.U8 64#usize) (a4 : Array Std.U8 32#usize)
  (z3 : zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  (z4 : zeroize.Zeroizing (Array Std.U8 64#usize))
  (others : alloc.vec.Vec Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8)
  (v6 : alloc.vec.Vec ((alloc.vec.Vec Std.U8) × (zeroize.Zeroizing (Array
  Std.U8 32#usize)))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8) × (alloc.vec.Vec ((alloc.vec.Vec Std.U8) × (zeroize.Zeroizing
    (Array Std.U8 32#usize))))) (core.result.Result (keygen.KeyGen ×
    (alloc.vec.Vec Std.U8)) pingo.Abort))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none =>
    ok (done (core.result.Result.Ok
      ({
         s :=
           { plan := p, n := i1, did := a, keys := v, seeds := v1, counts := v2
           },
         i,
         round := 1#u8,
         lasting := z,
         run := z1,
         held := v3,
         dealers := v4,
         seeds := z2,
         sent := v6,
         own := a1,
         listed := v5,
         sid := a2,
         salt := a3,
         rho := a4,
         part := z3,
         sd := z4
       }, out)))
  | some a5 =>
    let j ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        others a5
    let s ←
      keygen.Setup.kem
        { plan := p, n := i1, did := a, keys := v, seeds := v1, counts := v2 }
        j
    let z5 ←
      keygen.KeyGen.draw 32#usize
        {
          s :=
            {
              plan := p,
              n := i1,
              did := a,
              keys := v,
              seeds := v1,
              counts := v2
            },
          i,
          round := 1#u8,
          lasting := z,
          run := z1,
          held := v3,
          dealers := v4,
          seeds := z2,
          sent := v6,
          own := a1,
          listed := v5,
          sid := a2,
          salt := a3,
          rho := a4,
          part := z3,
          sd := z4
        } 2#u8 j
    let a6 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) z5
    let o1 ← pingo.ext.encaps s a6
    let r ← core.option.Option.ok_or o1 pingo.Abort.Refused
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let (ct1, ss) := val
      let s1 ←
        lift (Array.to_slice
          (Array.make 13#usize [
            112#u8, 105#u8, 110#u8, 103#u8, 111#u8, 47#u8, 107#u8, 101#u8,
            121#u8, 45#u8, 112#u8, 97#u8, 100#u8
            ]))
      let s2 ← lift (Array.to_slice a1)
      let s3 := alloc.vec.Vec.deref ct1
      let a7 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes)) ss
      let x ← keygen.KeyGen.keyed s1 a i j s2 s3 a7
      let pad ← mldsa.keccak.Xof.finish x
      let s4 := alloc.vec.Vec.deref ct1
      let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s4
      let «from» := alloc.vec.Vec.len out1
      let i2 := alloc.vec.Vec.len v3
      let out2 ←
        keygen.KeyGen.begin_loop2_loop0 { start := 0#usize, «end» := i2 } i
          out1 v3 v4 z2 j pad
      let s5 ←
        lift (Array.to_slice
          (Array.make 13#usize [
            112#u8, 105#u8, 110#u8, 103#u8, 111#u8, 47#u8, 107#u8, 101#u8,
            121#u8, 45#u8, 116#u8, 97#u8, 103#u8
            ]))
      let s6 ← lift (Array.to_slice a1)
      let s7 := alloc.vec.Vec.deref ct1
      let a8 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes)) ss
      let x1 ← keygen.KeyGen.keyed s5 a i j s6 s7 a8
      let s8 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
          Std.U8) out2 { start := «from» }
      let tag ← mldsa.keccak.Xof.with x1 s8
      let a9 ← mldsa.keccak.Xof.digest32 tag
      let s9 ← lift (Array.to_slice a9)
      let out3 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out2 s9
      let v7 ← alloc.vec.Vec.push v6 val
      ok (cont (iter1, out3, v7))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (keygen.KeyGen × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
          pingo.Abort) residual
      ok (done r1)

/-- [glaze_helped::keygen::{glaze_helped::keygen::KeyGen}::begin]: loop 2:
    Source: 'glaze/helped/src/keygen.rs' -/
@[rust_loop]
def _root_.glaze_helped.keygen.KeyGen.begin_loop2
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (out : alloc.vec.Vec Std.U8) (p : rows.Plan) (i1 : Std.Usize)
  (a : Array Std.U8 64#usize) (v : alloc.vec.Vec Std.U8)
  (v1 : alloc.vec.Vec (Std.U64 × Std.Usize)) (v2 : alloc.vec.Vec Std.Usize)
  (z : zeroize.Zeroizing (Array Std.U8 64#usize))
  (z1 : zeroize.Zeroizing (Array Std.U8 64#usize)) (v3 : alloc.vec.Vec Std.U64)
  (v4 : alloc.vec.Vec Std.Usize)
  (z2 : zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  (v5 : alloc.vec.Vec ((alloc.vec.Vec Std.U8) × (zeroize.Zeroizing (Array
  Std.U8 32#usize)))) (a1 : Array Std.U8 64#usize) (v6 : alloc.vec.Vec Std.U8)
  (a2 : Array Std.U8 64#usize) (a3 : Array Std.U8 64#usize)
  (a4 : Array Std.U8 32#usize) (z3 : zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  (z4 : zeroize.Zeroizing (Array Std.U8 64#usize))
  (others : alloc.vec.Vec Std.Usize) :
  Result (core.result.Result (keygen.KeyGen × (alloc.vec.Vec Std.U8))
    pingo.Abort)
  := do
  loop
    (fun (iter1, out1, v7) => keygen.KeyGen.begin_loop2.body i p i1 a v v1 v2 z
      z1 v3 v4 z2 a1 v6 a2 a3 a4 z3 z4 others iter1 out1 v7)
    (iter, out, v5)

/-- [glaze_helped::keygen::{glaze_helped::keygen::KeyGen}::begin]:
    Source: 'glaze/helped/src/keygen.rs' -/
def _root_.glaze_helped.keygen.KeyGen.begin
  (s : keygen.Setup) (seed : Array Std.U8 64#usize) (i : Std.Usize)
  (fresh : Array Std.U8 64#usize) :
  Result (core.result.Result (keygen.KeyGen × (alloc.vec.Vec Std.U8))
    pingo.Abort)
  := do
  if i >= s.n
  then ok (core.result.Result.Err pingo.Abort.Refused)
  else
    let i1 ← keygen.KEYS
    let i2 ← i1 * i
    let i3 ← i + 1#usize
    let i4 ← keygen.KEYS
    let i5 ← i4 * i3
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
        s.keys { start := i2, «end» := i5 }
    let v ← pingo.keygen.enrol seed
    let z ←
      zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v
    let v1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) z
    let s2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice Std.U8) v1
        ()
    let b ←
      core.cmp.PartialEq.ne.trait_default (Slice.Insts.CoreCmpPartialEqSlice
        core.cmp.PartialEqU8) s1 s2
    if b
    then ok (core.result.Result.Err pingo.Abort.Refused)
    else
      let i6 ← rows.Plan.held s.plan
      let r ← pingo.memory.space Std.U64 i6
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let i7 ← rows.Plan.held s.plan
        let r1 ← pingo.memory.space Std.Usize i7
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue val1 =>
          let i8 := alloc.vec.Vec.len s.seeds
          let (held, dealers) ←
            keygen.KeyGen.begin_loop0 { start := 0#usize, «end» := i8 } 
              s.seeds i val val1
          let s3 := alloc.vec.Vec.deref held
          let r2 ← rows.Plan.covered s.plan s3
          let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
          match cf2 with
          | core.ops.control_flow.ControlFlow.Continue val2 =>
            if val2
            then
              let i9 := alloc.vec.Vec.len held
              let i10 ← 32#usize * i9
              let r3 ←
                pingo.memory.room core.clone.CloneU8 (zeroize.Zeroize.Blanket
                  U8.Insts.ZeroizeDefaultIsZeroes) i10 0#u8
              let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
              match cf3 with
              | core.ops.control_flow.ControlFlow.Continue val3 =>
                let i11 ← keygen.Setup.first s i
                let r4 ← pingo.memory.space Std.U8 i11
                let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r4
                match cf4 with
                | core.ops.control_flow.ControlFlow.Continue val4 =>
                  let s4 ←
                    lift (Array.to_slice
                      (Array.make 13#usize [
                        112#u8, 105#u8, 110#u8, 103#u8, 111#u8, 47#u8, 107#u8,
                        101#u8, 121#u8, 45#u8, 114#u8, 117#u8, 110#u8
                        ]))
                  let s5 ← lift (Array.to_slice seed)
                  let s6 ← lift (Array.to_slice s.did)
                  let a ← keygen.number i
                  let s7 ← lift (Array.to_slice a)
                  let s8 ← lift (Array.to_slice fresh)
                  let s9 ←
                    lift (Array.to_slice
                      (Array.make 4#usize [ s5, s6, s7, s8 ]))
                  let x ← keygen.hash s4 s9
                  let z1 ← keygen.secret 64#usize x
                  let z2 ←
                    zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 64#usize
                      (zeroize.Zeroize.Blanket
                      U8.Insts.ZeroizeDefaultIsZeroes)) seed
                  let v2 :=
                    alloc.vec.Vec.with_capacity ((alloc.vec.Vec Std.U8) ×
                      (zeroize.Zeroizing (Array Std.U8 32#usize))) s.n
                  let i12 ← keygen.Setup.part s
                  let v3 := alloc.vec.Vec.with_capacity Std.U8 i12
                  let z3 ←
                    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
                      (zeroize.Zeroize.Blanket
                      U8.Insts.ZeroizeDefaultIsZeroes)) v3
                  let a1 := Array.repeat 64#usize 0#u8
                  let z4 ←
                    zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 64#usize
                      (zeroize.Zeroize.Blanket
                      U8.Insts.ZeroizeDefaultIsZeroes)) a1
                  let a2 := Array.repeat 64#usize 0#u8
                  let a3 := Array.repeat 64#usize 0#u8
                  let a4 := Array.repeat 64#usize 0#u8
                  let a5 := Array.repeat 32#usize 0#u8
                  let coin ←
                    keygen.KeyGen.draw 64#usize
                      {
                        s,
                        i,
                        round := 1#u8,
                        lasting := z2,
                        run := z1,
                        held,
                        dealers,
                        seeds := val3,
                        sent := v2,
                        own := a2,
                        listed := (alloc.vec.Vec.new Std.U8),
                        sid := a3,
                        salt := a4,
                        rho := a5,
                        part := z3,
                        sd := z4
                      } 0#u8 0#usize
                  let s10 ←
                    lift (Array.to_slice
                      (Array.make 14#usize [
                        112#u8, 105#u8, 110#u8, 103#u8, 111#u8, 47#u8, 107#u8,
                        101#u8, 121#u8, 45#u8, 99#u8, 111#u8, 105#u8, 110#u8
                        ]))
                  let s11 ← lift (Array.to_slice s.did)
                  let a6 ← keygen.number i
                  let s12 ← lift (Array.to_slice a6)
                  let a7 ←
                    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                      (Array.Insts.ZeroizeZeroize 64#usize
                      (zeroize.Zeroize.Blanket
                      U8.Insts.ZeroizeDefaultIsZeroes)) coin
                  let s13 ←
                    core.array.Array.index (core.ops.index.IndexSlice
                      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a7 ()
                  let s14 ←
                    lift (Array.to_slice
                      (Array.make 3#usize [ s11, s12, s13 ]))
                  let x1 ← keygen.hash s10 s14
                  let a8 ← mldsa.keccak.Xof.digest64 x1
                  let a9 ←
                    ct.open (Array.Insts.CoreMarkerCopy 64#usize
                      core.marker.CopyU8) a8
                  let i13 := alloc.vec.Vec.len held
                  let z5 ←
                    keygen.KeyGen.begin_loop1
                      { start := 0#usize, «end» := i13 } i s.plan s.n 
                      s.did s.keys s.seeds s.counts z2 z1 held dealers val3 v2
                      a9 (alloc.vec.Vec.new Std.U8) a3 a4 a5 z3 z4
                  let s15 ← lift (Array.to_slice a9)
                  let out ←
                    alloc.vec.Vec.extend_from_slice core.clone.CloneU8 val4 s15
                  let others ←
                    keygen.KeyGen.others
                      {
                        s,
                        i,
                        round := 1#u8,
                        lasting := z2,
                        run := z1,
                        held,
                        dealers,
                        seeds := z5,
                        sent := v2,
                        own := a9,
                        listed := (alloc.vec.Vec.new Std.U8),
                        sid := a3,
                        salt := a4,
                        rho := a5,
                        part := z3,
                        sd := z4
                      }
                  let i14 := alloc.vec.Vec.len others
                  keygen.KeyGen.begin_loop2 { start := 0#usize, «end» := i14 }
                    i out s.plan s.n s.did s.keys s.seeds s.counts z2 z1 held
                    dealers z5 v2 a9 (alloc.vec.Vec.new Std.U8) a3 a4 a5 z3 z4
                    others
                | core.ops.control_flow.ControlFlow.Break residual =>
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                    (keygen.KeyGen × (alloc.vec.Vec Std.U8))
                    (core.convert.FromSame pingo.Abort) residual
              | core.ops.control_flow.ControlFlow.Break residual =>
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  (keygen.KeyGen × (alloc.vec.Vec Std.U8))
                  (core.convert.FromSame pingo.Abort) residual
            else ok (core.result.Result.Err pingo.Abort.Refused)
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (keygen.KeyGen × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
              pingo.Abort) residual
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (keygen.KeyGen × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
            pingo.Abort) residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (keygen.KeyGen × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
          pingo.Abort) residual

/-- [glaze_helped::keygen::{glaze_helped::keygen::KeyGen}::start]:
    Source: 'glaze/helped/src/keygen.rs' -/
def _root_.glaze_helped.keygen.KeyGen.start
  (seed : Array Std.U8 64#usize) (served : Array Std.U8 64#usize)
  (i : Std.Usize) (description : Slice Std.U8) (fresh : Array Std.U8 64#usize)
  :
  Result (core.result.Result (keygen.KeyGen × (alloc.vec.Vec Std.U8))
    pingo.Abort)
  := do
  let r ← keygen.Setup.read description
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let r1 ← keygen.Setup.serves val served
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let r2 ← keygen.Setup.deal val1
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        keygen.KeyGen.begin val2 seed i fresh
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (keygen.KeyGen × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
          pingo.Abort) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (keygen.KeyGen × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
        pingo.Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (keygen.KeyGen × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
      pingo.Abort) residual

/-- [glaze_helped::keygen::{glaze_helped::keygen::KeyGen}::signed]:
    Source: 'glaze/helped/src/keygen.rs' -/
def _root_.glaze_helped.keygen.KeyGen.signed
  (self : keygen.KeyGen) (kid : Array Std.U8 64#usize) :
  Result (core.result.Result (alloc.vec.Vec Std.U8) pingo.Abort)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 20#usize [
        112#u8, 105#u8, 110#u8, 103#u8, 111#u8, 47#u8, 101#u8, 110#u8, 114#u8,
        111#u8, 108#u8, 45#u8, 105#u8, 100#u8, 101#u8, 110#u8, 116#u8, 105#u8,
        116#u8, 121#u8
        ]))
  let a ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (Array.Insts.ZeroizeZeroize
      64#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
      self.lasting
  let s1 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a ()
  let s2 ← lift (Array.to_slice (Array.make 1#usize [ s1 ]))
  let x ← keygen.hash s s2
  let identity ← keygen.secret 32#usize x
  let a1 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (Array.Insts.ZeroizeZeroize
      32#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
      identity
  let v ← keygen.certifies kid self.i
  let s3 := alloc.vec.Vec.deref v
  let z ← keygen.KeyGen.draw_on 32#usize self 4#u8 kid
  let a2 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (Array.Insts.ZeroizeZeroize
      32#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) z
  let o ← pingo.ext.sign a1 keygen.CONTEXT s3 a2
  core.option.Option.ok_or o pingo.Abort.Own

/-- [glaze_helped::keygen::{glaze_helped::keygen::KeyGen}::unpadded]:
    Source: 'glaze/helped/src/keygen.rs' -/
def _root_.glaze_helped.keygen.KeyGen.unpadded
  (self : keygen.KeyGen) (j : Std.Usize) (sd : Slice Std.U8) :
  Result (core.result.Result (alloc.vec.Vec Std.U8) pingo.Abort)
  := do
  let s ← keygen.sealing self.sid j sd
  let com := Array.repeat 64#usize 0#u8
  let i ← keygen.Setup.part self.s
  let entry ← 64#usize + i
  let «at» ← entry * j
  let (s1, to_slice_mut_back) ← lift (Array.to_slice_mut com)
  let (s2, s3) ← mldsa.keccak.Stream.squeeze s s1
  let com1 := to_slice_mut_back s3
  let i1 ← «at» + 64#usize
  let s4 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
      self.listed { start := «at», «end» := i1 }
  let b ← Array.Insts.CoreCmpPartialEqSlice.ne core.cmp.PartialEqU8 com1 s4
  if b
  then ok (core.result.Result.Err pingo.Abort.Test)
  else
    let i2 ← «at» + 64#usize
    let i3 ← «at» + entry
    let s5 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
        self.listed { start := i2, «end» := i3 }
    let part ← alloc.slice.Slice.to_vec core.clone.CloneU8 s5
    let (s6, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut part)
    let (_, s7) ← keygen.cover s2 s6
    let part1 := deref_mut_back s7
    ok (core.result.Result.Ok part1)

/-- [glaze_helped::keygen::{glaze_helped::keygen::KeyGen}::lst]:
    Source: 'glaze/helped/src/keygen.rs' -/
def _root_.glaze_helped.keygen.KeyGen.lst
  (self : keygen.KeyGen) : Result (Array Std.U8 64#usize) := do
  let s ←
    lift (Array.to_slice
      (Array.make 14#usize [
        112#u8, 105#u8, 110#u8, 103#u8, 111#u8, 47#u8, 107#u8, 101#u8, 121#u8,
        45#u8, 108#u8, 105#u8, 115#u8, 116#u8
        ]))
  let s1 ← lift (Array.to_slice self.sid)
  let s2 := alloc.vec.Vec.deref self.listed
  let s3 ← lift (Array.to_slice (Array.make 2#usize [ s1, s2 ]))
  let x ← keygen.hash s s3
  mldsa.keccak.Xof.digest64 x

/-- [glaze_helped::keygen::{glaze_helped::keygen::KeyGen}::summed]: loop body 1:
    Source: 'glaze/helped/src/keygen.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.keygen.KeyGen.summed_loop0_loop0.body
  (less : alloc.vec.Vec (Array Std.U32 256#usize))
  (iter : core.ops.range.Range Std.Usize)
  (t : alloc.vec.Vec (Array Std.U32 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U32 256#usize))) (alloc.vec.Vec (Array Std.U32 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done t)
  | some l =>
    let (a, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U32 256#usize)) t l
    let a1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U32
        256#usize)) less l
    let a2 ← mldsa.ring.sub_assign a a1
    let t1 := index_mut_back a2
    ok (cont (iter1, t1))

/-- [glaze_helped::keygen::{glaze_helped::keygen::KeyGen}::summed]: loop 1:
    Source: 'glaze/helped/src/keygen.rs' -/
@[rust_loop]
def _root_.glaze_helped.keygen.KeyGen.summed_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (t : alloc.vec.Vec (Array Std.U32 256#usize))
  (less : alloc.vec.Vec (Array Std.U32 256#usize)) :
  Result (alloc.vec.Vec (Array Std.U32 256#usize))
  := do
  loop
    (fun (iter1, t1) => keygen.KeyGen.summed_loop0_loop0.body less iter1 t1)
    (iter, t)

/-- [glaze_helped::keygen::{glaze_helped::keygen::KeyGen}::summed]: loop body 0:
    Source: 'glaze/helped/src/keygen.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.keygen.KeyGen.summed_loop0.body
  (p : rows.Plan) (i : Std.Usize) (a : Array Std.U8 64#usize)
  (v : alloc.vec.Vec Std.U8) (v1 : alloc.vec.Vec (Std.U64 × Std.Usize))
  (v2 : alloc.vec.Vec Std.Usize) (i1 : Std.Usize) (i2 : Std.U8)
  (z : zeroize.Zeroizing (Array Std.U8 64#usize))
  (z1 : zeroize.Zeroizing (Array Std.U8 64#usize)) (v3 : alloc.vec.Vec Std.U64)
  (v4 : alloc.vec.Vec Std.Usize)
  (z2 : zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  (v5 : alloc.vec.Vec ((alloc.vec.Vec Std.U8) × (zeroize.Zeroizing (Array
  Std.U8 32#usize)))) (a1 : Array Std.U8 64#usize) (v6 : alloc.vec.Vec Std.U8)
  (a2 : Array Std.U8 64#usize) (a3 : Array Std.U8 64#usize)
  (a4 : Array Std.U8 32#usize) (z3 : zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  (z4 : zeroize.Zeroizing (Array Std.U8 64#usize)) (row : rows.Row)
  (cut : Std.Usize) (count : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (r : pingo.wire.Reader) (steps : alloc.vec.Vec Std.U32)
  (t : alloc.vec.Vec (Array Std.U32 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × pingo.wire.Reader ×
    (alloc.vec.Vec Std.U32) × (alloc.vec.Vec (Array Std.U32 256#usize)))
    (core.result.Result (alloc.vec.Vec Std.U8) pingo.Abort))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none =>
    let r1 ← pingo.wire.Reader.done r
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let packed := alloc.vec.Vec.with_capacity Std.U8 cut
      let s := alloc.vec.Vec.deref steps
      let packed1 ← pingo.wire.pack s pingo.ramp.GRID packed
      let s1 := alloc.vec.Vec.deref packed1
      let r2 ← key.fraction row s1
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let s2 := alloc.vec.Vec.deref val
        let less ← pingo.keygen.image_of a4 s2
        let i3 ← pingo.params.K
        let t1 ←
          keygen.KeyGen.summed_loop0_loop0 { start := 0#usize, «end» := i3 } t
            less
        let lst ←
          keygen.KeyGen.lst
            {
              s :=
                {
                  plan := p,
                  n := i,
                  did := a,
                  keys := v,
                  seeds := v1,
                  counts := v2
                },
              i := i1,
              round := i2,
              lasting := z,
              run := z1,
              held := v3,
              dealers := v4,
              seeds := z2,
              sent := v5,
              own := a1,
              listed := v6,
              sid := a2,
              salt := a3,
              rho := a4,
              part := z3,
              sd := z4
            }
        let s3 := alloc.vec.Vec.deref steps
        let s4 := alloc.vec.Vec.deref t1
        let v7 ←
          pingo.key.record (Array.make 4#usize [ a, a2, lst, a3 ]) a4 s3 s4
        ok (done (core.result.Result.Ok v7))
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec Std.U8) (core.convert.FromSame pingo.Abort) residual
        ok (done r3)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame pingo.Abort) residual
      ok (done r2)
  | some j =>
    let (r1, r2) ← pingo.wire.Reader.take r 64#usize
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let r3 ←
        keygen.KeyGen.unpadded
          {
            s :=
              {
                plan := p,
                n := i,
                did := a,
                keys := v,
                seeds := v1,
                counts := v2
              },
            i := i1,
            round := i2,
            lasting := z,
            run := z1,
            held := v3,
            dealers := v4,
            seeds := z2,
            sent := v5,
            own := a1,
            listed := v6,
            sid := a2,
            salt := a3,
            rho := a4,
            part := z3,
            sd := z4
          } j val
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut steps)
        let s1 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
            Std.U8) val1 { «end» := cut }
        let r4 ← pingo.wire.unpack s1 pingo.ramp.GRID count
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r4
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue val2 =>
          let s2 := alloc.vec.Vec.deref val2
          let s3 ← keygen.add_steps s s2
          let (s4, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut t)
          let s5 ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
              Std.U8) val1 { start := cut }
          let r5 ← pingo.key.image s5
          let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r5
          match cf3 with
          | core.ops.control_flow.ControlFlow.Continue val3 =>
            let s6 := alloc.vec.Vec.deref val3
            let s7 ← keygen.add_rows s4 s6
            let t1 := deref_mut_back1 s7
            let steps1 := deref_mut_back s3
            ok (cont (iter1, r2, steps1, t1))
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r6 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                (alloc.vec.Vec Std.U8) (core.convert.FromSame pingo.Abort)
                residual
            ok (done r6)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r5 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (alloc.vec.Vec Std.U8) (core.convert.FromSame pingo.Abort)
              residual
          ok (done r5)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r4 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec Std.U8) (core.convert.FromSame pingo.Abort) residual
        ok (done r4)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r3 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame pingo.Abort) residual
      ok (done r3)

/-- [glaze_helped::keygen::{glaze_helped::keygen::KeyGen}::summed]: loop 0:
    Source: 'glaze/helped/src/keygen.rs' -/
@[rust_loop]
def _root_.glaze_helped.keygen.KeyGen.summed_loop0
  (iter : core.ops.range.Range Std.Usize) (p : rows.Plan) (i : Std.Usize)
  (a : Array Std.U8 64#usize) (v : alloc.vec.Vec Std.U8)
  (v1 : alloc.vec.Vec (Std.U64 × Std.Usize)) (v2 : alloc.vec.Vec Std.Usize)
  (i1 : Std.Usize) (i2 : Std.U8)
  (z : zeroize.Zeroizing (Array Std.U8 64#usize))
  (z1 : zeroize.Zeroizing (Array Std.U8 64#usize)) (v3 : alloc.vec.Vec Std.U64)
  (v4 : alloc.vec.Vec Std.Usize)
  (z2 : zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  (v5 : alloc.vec.Vec ((alloc.vec.Vec Std.U8) × (zeroize.Zeroizing (Array
  Std.U8 32#usize)))) (a1 : Array Std.U8 64#usize) (v6 : alloc.vec.Vec Std.U8)
  (a2 : Array Std.U8 64#usize) (a3 : Array Std.U8 64#usize)
  (a4 : Array Std.U8 32#usize) (z3 : zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  (z4 : zeroize.Zeroizing (Array Std.U8 64#usize)) (r : pingo.wire.Reader)
  (row : rows.Row) (cut : Std.Usize) (count : Std.Usize)
  (steps : alloc.vec.Vec Std.U32) (t : alloc.vec.Vec (Array Std.U32 256#usize))
  :
  Result (core.result.Result (alloc.vec.Vec Std.U8) pingo.Abort)
  := do
  loop
    (fun (iter1, r1, steps1, t1) => keygen.KeyGen.summed_loop0.body p i a v v1
      v2 i1 i2 z z1 v3 v4 z2 v5 a1 v6 a2 a3 a4 z3 z4 row cut count iter1 r1
      steps1 t1)
    (iter, r, steps, t)

/-- [glaze_helped::keygen::{glaze_helped::keygen::KeyGen}::summed]:
    Source: 'glaze/helped/src/keygen.rs' -/
def _root_.glaze_helped.keygen.KeyGen.summed
  (self : keygen.KeyGen) (msg : Slice Std.U8) :
  Result (core.result.Result (alloc.vec.Vec Std.U8) pingo.Abort)
  := do
  let r ← pingo.wire.Reader.new msg
  let row ← rows.Plan.impl.row self.s.plan
  let cut ← key.fraction_len row
  let count ← key.fraction_count row
  let steps ← alloc.vec.from_elem core.clone.CloneU32 0#u32 count
  let a := Array.repeat 256#usize 0#u32
  let i ← pingo.params.K
  let t ←
    alloc.vec.from_elem (core.clone.CloneArray 256#usize core.clone.CloneU32) a
      i
  keygen.KeyGen.summed_loop0 { start := 0#usize, «end» := self.s.n }
    self.s.plan self.s.n self.s.did self.s.keys self.s.seeds self.s.counts
    self.i self.round self.lasting self.run self.held self.dealers self.seeds
    self.sent self.own self.listed self.sid self.salt self.rho self.part
    self.sd r row cut count steps t

/-- [glaze_helped::keygen::{glaze_helped::keygen::KeyGen}::certify]:
    Source: 'glaze/helped/src/keygen.rs' -/
def _root_.glaze_helped.keygen.KeyGen.certify
  (self : keygen.KeyGen) (msg : Slice Std.U8) :
  Result (core.result.Result ((Array Std.U8 64#usize) × (alloc.vec.Vec Std.U8)
    × (alloc.vec.Vec Std.U8)) pingo.Abort)
  := do
  let r ← keygen.KeyGen.summed self msg
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let s := alloc.vec.Vec.deref val
    let kid ← pingo.key.kid s
    let r1 ← keygen.KeyGen.signed self kid
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      ok (core.result.Result.Ok (kid, val, val1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        ((Array Std.U8 64#usize) × (alloc.vec.Vec Std.U8) × (alloc.vec.Vec
        Std.U8)) (core.convert.FromSame pingo.Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      ((Array Std.U8 64#usize) × (alloc.vec.Vec Std.U8) × (alloc.vec.Vec
      Std.U8)) (core.convert.FromSame pingo.Abort) residual

/-- [glaze_helped::keygen::{glaze_helped::keygen::KeyGen}::entries]:
    Source: 'glaze/helped/src/keygen.rs' -/
def _root_.glaze_helped.keygen.KeyGen.entries
  (self : keygen.KeyGen) (msg : Slice Std.U8) :
  Result ((core.result.Result Unit pingo.Abort) × keygen.KeyGen)
  := do
  let r ← pingo.wire.Reader.new msg
  let i ← keygen.Setup.part self.s
  let entry ← 64#usize + i
  let i1 ← entry * self.s.n
  let (r1, r2) ← pingo.wire.Reader.take r i1
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let r3 ← pingo.memory.copy val
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let r4 ← pingo.wire.Reader.done r2
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r4
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let «at» ← entry * self.i
        let i2 ← «at» + 64#usize
        let s ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
            Std.U8) val1 { start := «at», «end» := i2 }
        let b ←
          Slice.Insts.CoreCmpPartialEqArray.eq core.cmp.PartialEqU8 s self.own
        if b
        then
          let i3 ← «at» + 64#usize
          let i4 ← «at» + entry
          let s1 ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
              Std.U8) val1 { start := i3, «end» := i4 }
          let v ←
            zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
              (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
              U8.Insts.ZeroizeDefaultIsZeroes)) self.part
          let s2 ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice
              Std.U8) v ()
          let b1 ← core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 s1 s2
          if b1
          then ok (core.result.Result.Ok (), { self with listed := val1 })
          else
            ok (core.result.Result.Err pingo.Abort.Refused,
              { self with listed := val1 })
        else
          ok (core.result.Result.Err pingo.Abort.Refused,
            { self with listed := val1 })
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r5 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            Unit (core.convert.FromSame pingo.Abort) residual
        ok (r5, { self with listed := val1 })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r4 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame pingo.Abort) residual
      ok (r4, self)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r3 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame pingo.Abort) residual
    ok (r3, self)

/-- [glaze_helped::keygen::{glaze_helped::keygen::KeyGen}::open]:
    Source: 'glaze/helped/src/keygen.rs' -/
def _root_.glaze_helped.keygen.KeyGen.open
  (self : keygen.KeyGen) (msg : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) pingo.Abort) ×
    keygen.KeyGen)
  := do
  let (r, self1) ← keygen.KeyGen.entries self msg
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let a ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 64#usize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) self1.sd
    let s ← lift (Array.to_slice a)
    let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
    ok (core.result.Result.Ok v, self1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame pingo.Abort) residual
    ok (r1, self1)

/-- [glaze_helped::keygen::{glaze_helped::keygen::KeyGen}::check]: loop body 0:
    Source: 'glaze/helped/src/keygen.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.keygen.KeyGen.check_loop.body
  (row : rows.Row)
  (v : alloc.vec.Vec (zeroize.Zeroizing ((alloc.vec.Vec (Array Std.I64
  256#usize)) × (alloc.vec.Vec (Array Std.I64 256#usize)))))
  (d : pingo.params.Derived) (iter : core.ops.range.Range Std.Usize)
  (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done good)
  | some a =>
    if good
    then
      let z ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (zeroize.Zeroizing ((alloc.vec.Vec (Array Std.I64 256#usize)) ×
          (alloc.vec.Vec (Array Std.I64 256#usize))))) v a
      let (_, v1) ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (Pair.Insts.ZeroizeZeroize (alloc.vec.Vec.Insts.ZeroizeZeroize
          (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
          I64.Insts.ZeroizeDefaultIsZeroes)))
          (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
          256#usize (zeroize.Zeroize.Blanket
          I64.Insts.ZeroizeDefaultIsZeroes)))) z
      let s := alloc.vec.Vec.deref v1
      let i ← rows.Row.scale row
      let r ← pingo.shape.shape d s i
      let good1 ← core.result.Result.is_ok r
      ok (cont (iter1, good1))
    else ok (cont (iter1, false))

/-- [glaze_helped::keygen::{glaze_helped::keygen::KeyGen}::check]: loop 0:
    Source: 'glaze/helped/src/keygen.rs' -/
@[rust_loop]
def _root_.glaze_helped.keygen.KeyGen.check_loop
  (iter : core.ops.range.Range Std.Usize) (row : rows.Row)
  (v : alloc.vec.Vec (zeroize.Zeroizing ((alloc.vec.Vec (Array Std.I64
  256#usize)) × (alloc.vec.Vec (Array Std.I64 256#usize)))))
  (d : pingo.params.Derived) (good : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, good1) => keygen.KeyGen.check_loop.body row v d iter1 good1)
    (iter, good)

/-- [glaze_helped::keygen::{glaze_helped::keygen::KeyGen}::check]:
    Source: 'glaze/helped/src/keygen.rs' -/
def _root_.glaze_helped.keygen.KeyGen.check
  (self : keygen.KeyGen) :
  Result (core.result.Result (zeroize.Zeroizing (alloc.vec.Vec Std.I64))
    pingo.Abort)
  := do
  let row ← rows.Plan.impl.row self.s.plan
  let s := alloc.vec.Vec.deref self.held
  let v ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) self.seeds
  let s1 := alloc.vec.Vec.deref v
  let l ← pieces.Laws.new row
  let r ← rows.Plan.rests self.s.plan self.i
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let s2 := alloc.vec.Vec.deref val
    let r1 ←
      pieces.Laws.draw l self.s.plan
        { sid := self.sid, salt := self.salt, groups := s, seeds := s1 } 
        self.i s2
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let d ← rows.Row.shaping row
      let i := alloc.vec.Vec.len val1.shares
      let good ←
        keygen.KeyGen.check_loop { start := 0#usize, «end» := i } row
          val1.shares d val1.good
      if good
      then ok (core.result.Result.Ok val1.carried)
      else ok (core.result.Result.Err pingo.Abort.Own)
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (zeroize.Zeroizing (alloc.vec.Vec Std.I64)) (core.convert.FromSame
        pingo.Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (zeroize.Zeroizing (alloc.vec.Vec Std.I64)) (core.convert.FromSame
      pingo.Abort) residual

/-- [glaze_helped::keygen::{glaze_helped::keygen::KeyGen}::contribute]: loop body 0:
    Source: 'glaze/helped/src/keygen.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.keygen.KeyGen.contribute_loop0.body
  (carried : Slice Std.I64) (step : Std.U32)
  (iter : core.ops.range.Range Std.Usize)
  (lifted : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U32 256#usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec (Array Std.U32 256#usize)))) (zeroize.Zeroizing
    (alloc.vec.Vec (Array Std.U32 256#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done lifted)
  | some c =>
    let i ← Slice.index_usize carried c
    let i1 ← mldsa.ring.reduce_signed i
    let i2 ← mldsa.ring.mul i1 step
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
        256#usize (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)))
        lifted
    let i3 ← c / 256#usize
    let (a, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U32 256#usize)) v i3
    let i4 ← c % 256#usize
    let a1 ← Array.update a i4 i2
    let v1 := index_mut_back a1
    let z := deref_mut_back v1
    ok (cont (iter1, z))

/-- [glaze_helped::keygen::{glaze_helped::keygen::KeyGen}::contribute]: loop 0:
    Source: 'glaze/helped/src/keygen.rs' -/
@[rust_loop]
def _root_.glaze_helped.keygen.KeyGen.contribute_loop0
  (iter : core.ops.range.Range Std.Usize) (carried : Slice Std.I64)
  (step : Std.U32)
  (lifted : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U32 256#usize))) :
  Result (zeroize.Zeroizing (alloc.vec.Vec (Array Std.U32 256#usize)))
  := do
  loop
    (fun (iter1, lifted1) => keygen.KeyGen.contribute_loop0.body carried step
      iter1 lifted1)
    (iter, lifted)

/-- [glaze_helped::keygen::{glaze_helped::keygen::KeyGen}::contribute]: loop body 1:
    Source: 'glaze/helped/src/keygen.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.keygen.KeyGen.contribute_loop1.body
  (carried : Slice Std.I64) (iter : core.ops.range.Range Std.Usize)
  (fraction : zeroize.Zeroizing (alloc.vec.Vec Std.U32)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec Std.U32))) (zeroize.Zeroizing (alloc.vec.Vec Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done fraction)
  | some c =>
    let i ← Slice.index_usize carried c
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) fraction
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32) v
        c
    let i1 ← lift (IScalar.hcast .U32 i)
    let v1 := index_mut_back i1
    let fraction1 := deref_mut_back v1
    ok (cont (iter1, fraction1))

/-- [glaze_helped::keygen::{glaze_helped::keygen::KeyGen}::contribute]: loop 1:
    Source: 'glaze/helped/src/keygen.rs' -/
@[rust_loop]
def _root_.glaze_helped.keygen.KeyGen.contribute_loop1
  (iter : core.ops.range.Range Std.Usize) (carried : Slice Std.I64)
  (fraction : zeroize.Zeroizing (alloc.vec.Vec Std.U32)) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, fraction1) => keygen.KeyGen.contribute_loop1.body carried
      iter1 fraction1)
    (iter, fraction)

/-- [glaze_helped::keygen::{glaze_helped::keygen::KeyGen}::contribute]: loop body 3:
    Source: 'glaze/helped/src/keygen.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.keygen.KeyGen.contribute_loop2_loop0.body
  (i : Std.Usize) (j : Std.Usize)
  (image : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U32 256#usize)))
  (mask : mldsa.keccak.Stream) (c : Std.Usize) :
  Result (ControlFlow ((zeroize.Zeroizing (alloc.vec.Vec (Array Std.U32
    256#usize))) × mldsa.keccak.Stream × Std.Usize) (zeroize.Zeroizing
    (alloc.vec.Vec (Array Std.U32 256#usize))))
  := do
  let i1 ← pingo.params.K
  let i2 ← 256#usize * i1
  if c < i2
  then
    let (i3, mask1) ← mldsa.keccak.Stream.byte mask
    let i4 ← lift (UScalar.cast .U32 i3)
    let (i5, mask2) ← mldsa.keccak.Stream.byte mask1
    let i6 ← lift (UScalar.cast .U32 i5)
    let i7 ← i6 <<< 8#i32
    let low ← lift (i4 ||| i7)
    let (i8, mask3) ← mldsa.keccak.Stream.byte mask2
    let i9 ← lift (UScalar.cast .U32 i8)
    let i10 ← lift (i9 &&& 127#u32)
    let i11 ← i10 <<< 16#i32
    let x ← lift (low ||| i11)
    let b ← ct.open core.core.marker.CopyBool (x < mldsa.ring.Q)
    if b
    then
      let v ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
          256#usize (zeroize.Zeroize.Blanket
          U32.Insts.ZeroizeDefaultIsZeroes))) image
      let i12 ← c / 256#usize
      let a ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
          Std.U32 256#usize)) v i12
      let i13 ← c % 256#usize
      let y ← Array.index_usize a i13
      let i14 ← if j > i
                then mldsa.ring.add y x
                else mldsa.ring.sub y x
      let (v1, deref_mut_back) ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
          (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
          256#usize (zeroize.Zeroize.Blanket
          U32.Insts.ZeroizeDefaultIsZeroes))) image
      let i15 ← c / 256#usize
      let (a1, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
          Std.U32 256#usize)) v1 i15
      let i16 ← c % 256#usize
      let a2 ← Array.update a1 i16 i14
      let c1 ← c + 1#usize
      let v2 := index_mut_back a2
      let z := deref_mut_back v2
      ok (cont (z, mask3, c1))
    else ok (cont (image, mask3, c))
  else ok (done image)

/-- [glaze_helped::keygen::{glaze_helped::keygen::KeyGen}::contribute]: loop 3:
    Source: 'glaze/helped/src/keygen.rs' -/
@[rust_loop]
def _root_.glaze_helped.keygen.KeyGen.contribute_loop2_loop0
  (i : Std.Usize)
  (image : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U32 256#usize)))
  (j : Std.Usize) (mask : mldsa.keccak.Stream) (c : Std.Usize) :
  Result (zeroize.Zeroizing (alloc.vec.Vec (Array Std.U32 256#usize)))
  := do
  loop
    (fun (image1, mask1, c1) => keygen.KeyGen.contribute_loop2_loop0.body i j
      image1 mask1 c1)
    (image, mask, c)

/-- [glaze_helped::keygen::{glaze_helped::keygen::KeyGen}::contribute]: loop body 4:
    Source: 'glaze/helped/src/keygen.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.keygen.KeyGen.contribute_loop2_loop1.body
  (i : Std.Usize) (j : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (fraction : zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  (mask : mldsa.keccak.Stream) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec Std.U32)) × mldsa.keccak.Stream) (zeroize.Zeroizing
    (alloc.vec.Vec Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done fraction)
  | some c =>
    let (i1, mask1) ← mldsa.keccak.Stream.byte mask
    let i2 ← lift (UScalar.cast .U32 i1)
    let (i3, mask2) ← mldsa.keccak.Stream.byte mask1
    let i4 ← lift (UScalar.cast .U32 i3)
    let i5 ← i4 <<< 8#i32
    let x ← lift (i2 ||| i5)
    let i6 ←
      if j > i
      then
        do
        let v ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
            (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
            U32.Insts.ZeroizeDefaultIsZeroes)) fraction
        let i7 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v
            c
        ok (core.num.U32.wrapping_add i7 x)
      else
        do
        let v ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
            (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
            U32.Insts.ZeroizeDefaultIsZeroes)) fraction
        let i7 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v
            c
        ok (core.num.U32.wrapping_sub i7 x)
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) fraction
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32) v
        c
    let v1 := index_mut_back i6
    let fraction1 := deref_mut_back v1
    ok (cont (iter1, fraction1, mask2))

/-- [glaze_helped::keygen::{glaze_helped::keygen::KeyGen}::contribute]: loop 4:
    Source: 'glaze/helped/src/keygen.rs' -/
@[rust_loop]
def _root_.glaze_helped.keygen.KeyGen.contribute_loop2_loop1
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (fraction : zeroize.Zeroizing (alloc.vec.Vec Std.U32)) (j : Std.Usize)
  (mask : mldsa.keccak.Stream) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, fraction1, mask1) => keygen.KeyGen.contribute_loop2_loop1.body
      i j iter1 fraction1 mask1)
    (iter, fraction, mask)

/-- [glaze_helped::keygen::{glaze_helped::keygen::KeyGen}::contribute]: loop body 2:
    Source: 'glaze/helped/src/keygen.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.keygen.KeyGen.contribute_loop2.body
  (p : rows.Plan) (i : Std.Usize) (a : Array Std.U8 64#usize)
  (v : alloc.vec.Vec Std.U8) (v1 : alloc.vec.Vec (Std.U64 × Std.Usize))
  (v2 : alloc.vec.Vec Std.Usize) (i1 : Std.Usize) (i2 : Std.U8)
  (z : zeroize.Zeroizing (Array Std.U8 64#usize))
  (z1 : zeroize.Zeroizing (Array Std.U8 64#usize)) (v3 : alloc.vec.Vec Std.U64)
  (v4 : alloc.vec.Vec Std.Usize)
  (z2 : zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  (v5 : alloc.vec.Vec ((alloc.vec.Vec Std.U8) × (zeroize.Zeroizing (Array
  Std.U8 32#usize)))) (a1 : Array Std.U8 64#usize) (v6 : alloc.vec.Vec Std.U8)
  (a2 : Array Std.U8 64#usize) (a3 : Array Std.U8 64#usize)
  (a4 : Array Std.U8 32#usize) (z3 : zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  (z4 : zeroize.Zeroizing (Array Std.U8 64#usize))
  (others : alloc.vec.Vec Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (fraction : zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  (image : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U32 256#usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec Std.U32)) × (zeroize.Zeroizing (alloc.vec.Vec (Array Std.U32
    256#usize)))) ((zeroize.Zeroizing (alloc.vec.Vec Std.U32)) ×
    (zeroize.Zeroizing (alloc.vec.Vec (Array Std.U32 256#usize)))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (fraction, image))
  | some a5 =>
    let j ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        others a5
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        others a5
    let root ←
      keygen.KeyGen.pair_root
        {
          s :=
            { plan := p, n := i, did := a, keys := v, seeds := v1, counts := v2
            },
          i := i1,
          round := i2,
          lasting := z,
          run := z1,
          held := v3,
          dealers := v4,
          seeds := z2,
          sent := v5,
          own := a1,
          listed := v6,
          sid := a2,
          salt := a3,
          rho := a4,
          part := z3,
          sd := z4
        } i3
    let i4 ← 1#u64 <<< i1
    let i5 ← 1#u64 <<< j
    let i6 ← lift (i4 ||| i5)
    let pair ← lift (core.num.U64.to_le_bytes i6)
    let s ←
      lift (Array.to_slice
        (Array.make 14#usize [
          112#u8, 105#u8, 110#u8, 103#u8, 111#u8, 47#u8, 107#u8, 101#u8,
          121#u8, 45#u8, 109#u8, 97#u8, 115#u8, 107#u8
          ]))
    let s1 ← lift (Array.to_slice a3)
    let s2 ← lift (Array.to_slice pair)
    let a6 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 64#usize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) root
    let s3 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a6 ()
    let s4 ← lift (Array.to_slice (Array.make 3#usize [ s1, s2, s3 ]))
    let x ← keygen.hash s s4
    let mask ← mldsa.keccak.Xof.finish x
    let image1 ← keygen.KeyGen.contribute_loop2_loop0 i1 image j mask 0#usize
    let s5 ←
      lift (Array.to_slice
        (Array.make 18#usize [
          112#u8, 105#u8, 110#u8, 103#u8, 111#u8, 47#u8, 107#u8, 101#u8,
          121#u8, 45#u8, 102#u8, 114#u8, 97#u8, 99#u8, 116#u8, 105#u8, 111#u8,
          110#u8
          ]))
    let s6 ← lift (Array.to_slice a3)
    let s7 ← lift (Array.to_slice pair)
    let a7 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 64#usize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) root
    let s8 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a7 ()
    let s9 ← lift (Array.to_slice (Array.make 3#usize [ s6, s7, s8 ]))
    let x1 ← keygen.hash s5 s9
    let mask1 ← mldsa.keccak.Xof.finish x1
    let v7 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) fraction
    let i7 := alloc.vec.Vec.len v7
    let fraction1 ←
      keygen.KeyGen.contribute_loop2_loop1 { start := 0#usize, «end» := i7 } i1
        fraction j mask1
    ok (cont (iter1, fraction1, image1))

/-- [glaze_helped::keygen::{glaze_helped::keygen::KeyGen}::contribute]: loop 2:
    Source: 'glaze/helped/src/keygen.rs' -/
@[rust_loop]
def _root_.glaze_helped.keygen.KeyGen.contribute_loop2
  (iter : core.ops.range.Range Std.Usize) (p : rows.Plan) (i : Std.Usize)
  (a : Array Std.U8 64#usize) (v : alloc.vec.Vec Std.U8)
  (v1 : alloc.vec.Vec (Std.U64 × Std.Usize)) (v2 : alloc.vec.Vec Std.Usize)
  (i1 : Std.Usize) (i2 : Std.U8)
  (z : zeroize.Zeroizing (Array Std.U8 64#usize))
  (z1 : zeroize.Zeroizing (Array Std.U8 64#usize)) (v3 : alloc.vec.Vec Std.U64)
  (v4 : alloc.vec.Vec Std.Usize)
  (z2 : zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  (v5 : alloc.vec.Vec ((alloc.vec.Vec Std.U8) × (zeroize.Zeroizing (Array
  Std.U8 32#usize)))) (a1 : Array Std.U8 64#usize) (v6 : alloc.vec.Vec Std.U8)
  (a2 : Array Std.U8 64#usize) (a3 : Array Std.U8 64#usize)
  (a4 : Array Std.U8 32#usize) (z3 : zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  (z4 : zeroize.Zeroizing (Array Std.U8 64#usize))
  (fraction : zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  (image : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U32 256#usize)))
  (others : alloc.vec.Vec Std.Usize) :
  Result ((zeroize.Zeroizing (alloc.vec.Vec Std.U32)) × (zeroize.Zeroizing
    (alloc.vec.Vec (Array Std.U32 256#usize))))
  := do
  loop
    (fun (iter1, fraction1, image1) => keygen.KeyGen.contribute_loop2.body p i
      a v v1 v2 i1 i2 z z1 v3 v4 z2 v5 a1 v6 a2 a3 a4 z3 z4 others iter1
      fraction1 image1)
    (iter, fraction, image)

/-- [glaze_helped::keygen::{glaze_helped::keygen::KeyGen}::contribute]: loop body 5:
    Source: 'glaze/helped/src/keygen.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.keygen.KeyGen.contribute_loop3.body
  (iter : core.ops.range.Range Std.Usize)
  (fraction : zeroize.Zeroizing (alloc.vec.Vec Std.U32)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec Std.U32))) (zeroize.Zeroizing (alloc.vec.Vec Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done fraction)
  | some c =>
    let i ← 1#u32 <<< pingo.ramp.GRID
    let i1 ← i - 1#u32
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) fraction
    let (i2, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32) v
        c
    let i3 ← lift (i2 &&& i1)
    let v1 := index_mut_back i3
    let fraction1 := deref_mut_back v1
    ok (cont (iter1, fraction1))

/-- [glaze_helped::keygen::{glaze_helped::keygen::KeyGen}::contribute]: loop 5:
    Source: 'glaze/helped/src/keygen.rs' -/
@[rust_loop]
def _root_.glaze_helped.keygen.KeyGen.contribute_loop3
  (iter : core.ops.range.Range Std.Usize)
  (fraction : zeroize.Zeroizing (alloc.vec.Vec Std.U32)) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, fraction1) => keygen.KeyGen.contribute_loop3.body iter1
      fraction1)
    (iter, fraction)

/-- [glaze_helped::keygen::{glaze_helped::keygen::KeyGen}::contribute]: loop body 6:
    Source: 'glaze/helped/src/keygen.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.keygen.KeyGen.contribute_loop4.body
  (image : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U32 256#usize)))
  (iter : core.ops.range.Range Std.Usize)
  (z : zeroize.Zeroizing (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec Std.U8))) (zeroize.Zeroizing (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done z)
  | some j =>
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
        256#usize (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)))
        image
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U32
        256#usize)) v j
    let s ← lift (Array.to_slice a)
    let (v1, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) z
    let v2 ← pingo.wire.pack s 23#u32 v1
    let z1 := deref_mut_back v2
    ok (cont (iter1, z1))

/-- [glaze_helped::keygen::{glaze_helped::keygen::KeyGen}::contribute]: loop 6:
    Source: 'glaze/helped/src/keygen.rs' -/
@[rust_loop]
def _root_.glaze_helped.keygen.KeyGen.contribute_loop4
  (iter : core.ops.range.Range Std.Usize)
  (z : zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  (image : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U32 256#usize))) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, z1) => keygen.KeyGen.contribute_loop4.body image iter1 z1)
    (iter, z)

/-- [glaze_helped::keygen::{glaze_helped::keygen::KeyGen}::contribute]:
    Source: 'glaze/helped/src/keygen.rs' -/
def _root_.glaze_helped.keygen.KeyGen.contribute
  (self : keygen.KeyGen) (carried : Slice Std.I64) : Result keygen.KeyGen := do
  let r ← rows.Plan.impl.row self.s.plan
  let (stock, step) ←
    if r.stock
    then ok (true, 1#u32)
    else
      do
      let i ← 1#u32 <<< pingo.ramp.GRID
      let step1 ← pingo.key.inverse i
      ok (false, step1)
  let i ← if stock
          then ok 0#usize
          else pingo.ramp.SIZE
  let v ← alloc.vec.from_elem core.clone.CloneU32 0#u32 i
  let fraction ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) v
  let a := Array.repeat 256#usize 0#u32
  let i1 ← pingo.params.L
  let i2 ← pingo.params.K
  let i3 ← i1 + i2
  let v1 ←
    alloc.vec.from_elem (core.clone.CloneArray 256#usize core.clone.CloneU32) a
      i3
  let lifted ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes))) v1
  let i4 ← pingo.ramp.SIZE
  let lifted1 ←
    keygen.KeyGen.contribute_loop0 { start := 0#usize, «end» := i4 } carried
      step lifted
  let v2 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes)) fraction
  let i5 := alloc.vec.Vec.len v2
  let fraction1 ←
    keygen.KeyGen.contribute_loop1 { start := 0#usize, «end» := i5 } carried
      fraction
  let v3 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize 256#usize
      (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes))) lifted1
  let s := alloc.vec.Vec.deref v3
  let v4 ← pingo.keygen.image_of self.rho s
  let image ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes))) v4
  let others ← keygen.KeyGen.others self
  let i6 := alloc.vec.Vec.len others
  let (fraction2, image1) ←
    keygen.KeyGen.contribute_loop2 { start := 0#usize, «end» := i6 }
      self.s.plan self.s.n self.s.did self.s.keys self.s.seeds self.s.counts
      self.i self.round self.lasting self.run self.held self.dealers 
      self.seeds self.sent self.own self.listed self.sid self.salt self.rho
      self.part self.sd fraction1 image others
  let v5 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes)) fraction2
  let i7 := alloc.vec.Vec.len v5
  let fraction3 ←
    keygen.KeyGen.contribute_loop3 { start := 0#usize, «end» := i7 } fraction2
  let v6 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes)) fraction3
  let s1 := alloc.vec.Vec.deref v6
  let (v7, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) self.part
  let v8 ← pingo.wire.pack s1 pingo.ramp.GRID v7
  let i8 ← pingo.params.K
  let z := deref_mut_back v8
  let z1 ←
    keygen.KeyGen.contribute_loop4 { start := 0#usize, «end» := i8 } z image1
  ok { self with part := z1 }

/-- [glaze_helped::keygen::{glaze_helped::keygen::KeyGen}::bind]:
    Source: 'glaze/helped/src/keygen.rs' -/
def _root_.glaze_helped.keygen.KeyGen.bind
  (self : keygen.KeyGen) (carried : Slice Std.I64) :
  Result ((alloc.vec.Vec Std.U8) × keygen.KeyGen)
  := do
  let self1 ← keygen.KeyGen.contribute self carried
  let i ← 1#u64 <<< self1.i
  let s := alloc.vec.Vec.deref self1.held
  let v ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) self1.seeds
  let s1 := alloc.vec.Vec.deref v
  let root ← pieces.root self1.sid i s s1
  let a ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (Array.Insts.ZeroizeZeroize
      64#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) root
  let z ← keygen.KeyGen.draw_on 64#usize self1 3#u8 a
  let a1 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (Array.Insts.ZeroizeZeroize
      64#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) z
  let s2 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a1 ()
  let s3 ← keygen.sealing self1.sid self1.i s2
  let (s4, to_slice_mut_back) ← lift (Array.to_slice_mut self1.own)
  let (s5, s6) ← mldsa.keccak.Stream.squeeze s3 s4
  let (v1, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) self1.part
  let (s7, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v1)
  let (_, s8) ← keygen.cover s5 s7
  let a2 := to_slice_mut_back s6
  let a3 ← ct.open (Array.Insts.CoreMarkerCopy 64#usize core.marker.CopyU8) a2
  let v2 := deref_mut_back1 s8
  let z1 := deref_mut_back v2
  let v3 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) z1
  let s9 := alloc.vec.Vec.deref v3
  ct.open_slice core.marker.CopyU8 s9
  let s10 ← lift (Array.to_slice a3)
  let out ← alloc.slice.Slice.to_vec core.clone.CloneU8 s10
  let v4 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) z1
  let s11 := alloc.vec.Vec.deref v4
  let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s11
  ok (out1, { self1 with own := a3, part := z1, sd := z })

/-- [glaze_helped::keygen::{glaze_helped::keygen::KeyGen}::same_of]:
    Source: 'glaze/helped/src/keygen.rs' -/
def _root_.glaze_helped.keygen.KeyGen.same_of
  (self : keygen.KeyGen) («from» : Std.Usize) («to» : Std.Usize)
  (j : Std.Usize)
  (link : ((alloc.vec.Vec Std.U8) × (zeroize.Zeroizing (Array Std.U8
  32#usize)))) :
  Result mldsa.keccak.Xof
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 14#usize [
        112#u8, 105#u8, 110#u8, 103#u8, 111#u8, 47#u8, 107#u8, 101#u8, 121#u8,
        45#u8, 115#u8, 97#u8, 109#u8, 101#u8
        ]))
  let s1 ← lift (Array.to_slice (Std.Array.empty Std.U8))
  let (v, z) := link
  let s2 := alloc.vec.Vec.deref v
  let a ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (Array.Insts.ZeroizeZeroize
      32#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) z
  let x ← keygen.KeyGen.keyed s self.sid «from» «to» s1 s2 a
  let z1 ← keygen.KeyGen.pair_root self j
  let a1 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (Array.Insts.ZeroizeZeroize
      64#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) z1
  let s3 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a1 ()
  mldsa.keccak.Xof.with x s3

/-- [glaze_helped::keygen::{glaze_helped::keygen::KeyGen}::agreed]: loop body 0:
    Source: 'glaze/helped/src/keygen.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.keygen.KeyGen.agreed_loop.body
  (self : keygen.KeyGen) (others : Slice Std.Usize) (sames : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize) :
  Result (ControlFlow (core.ops.range.Range Std.Usize) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done true)
  | some a =>
    let i ← Slice.index_usize others a
    let i1 ← Slice.index_usize others a
    let p ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        ((alloc.vec.Vec Std.U8) × (zeroize.Zeroizing (Array Std.U8 32#usize))))
        self.sent a
    let x ← keygen.KeyGen.same_of self i self.i i1 p
    let z ← keygen.secret 32#usize x
    let a1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) z
    let s ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a1 ()
    let i2 ← 32#usize * a
    let i3 ← 32#usize * a
    let i4 ← i3 + 32#usize
    let s1 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) sames { start := i2, «end» := i4 }
    let b ← keygen.same s s1
    if b
    then ok (cont iter1)
    else ok (done false)

/-- [glaze_helped::keygen::{glaze_helped::keygen::KeyGen}::agreed]: loop 0:
    Source: 'glaze/helped/src/keygen.rs' -/
@[rust_loop]
def _root_.glaze_helped.keygen.KeyGen.agreed_loop
  (iter : core.ops.range.Range Std.Usize) (self : keygen.KeyGen)
  (others : Slice Std.Usize) (sames : Slice Std.U8) :
  Result Bool
  := do
  loop
    (fun iter1 => keygen.KeyGen.agreed_loop.body self others sames iter1)
    iter

/-- [glaze_helped::keygen::{glaze_helped::keygen::KeyGen}::agreed]:
    Source: 'glaze/helped/src/keygen.rs' -/
def _root_.glaze_helped.keygen.KeyGen.agreed
  (self : keygen.KeyGen) (others : Slice Std.Usize) (sames : Slice Std.U8) :
  Result Bool
  := do
  let i := Slice.len others
  keygen.KeyGen.agreed_loop { start := 0#usize, «end» := i } self others sames

/-- [glaze_helped::keygen::{glaze_helped::keygen::KeyGen}::coin_of]:
    Source: 'glaze/helped/src/keygen.rs' -/
def _root_.glaze_helped.keygen.KeyGen.coin_of
  (self : keygen.KeyGen) (j : Std.Usize) (coin : Slice Std.U8) :
  Result (Array Std.U8 64#usize)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 14#usize [
        112#u8, 105#u8, 110#u8, 103#u8, 111#u8, 47#u8, 107#u8, 101#u8, 121#u8,
        45#u8, 99#u8, 111#u8, 105#u8, 110#u8
        ]))
  let s1 ← lift (Array.to_slice self.s.did)
  let a ← keygen.number j
  let s2 ← lift (Array.to_slice a)
  let s3 ← lift (Array.to_slice (Array.make 3#usize [ s1, s2, coin ]))
  let x ← keygen.hash s s3
  mldsa.keccak.Xof.digest64 x

/-- [glaze_helped::keygen::{glaze_helped::keygen::KeyGen}::opened]: loop body 0:
    Source: 'glaze/helped/src/keygen.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.keygen.KeyGen.opened_loop.body
  (p : rows.Plan) (i : Std.Usize) (a : Array Std.U8 64#usize)
  (v : alloc.vec.Vec Std.U8) (v1 : alloc.vec.Vec (Std.U64 × Std.Usize))
  (v2 : alloc.vec.Vec Std.Usize) (i1 : Std.Usize) (i2 : Std.U8)
  (z : zeroize.Zeroizing (Array Std.U8 64#usize))
  (z1 : zeroize.Zeroizing (Array Std.U8 64#usize)) (v3 : alloc.vec.Vec Std.U64)
  (v4 : alloc.vec.Vec Std.Usize)
  (z2 : zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  (v5 : alloc.vec.Vec ((alloc.vec.Vec Std.U8) × (zeroize.Zeroizing (Array
  Std.U8 32#usize)))) (a1 : Array Std.U8 64#usize) (v6 : alloc.vec.Vec Std.U8)
  (a2 : Array Std.U8 64#usize) (a3 : Array Std.U8 64#usize)
  (a4 : Array Std.U8 32#usize) (z3 : zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  (z4 : zeroize.Zeroizing (Array Std.U8 64#usize)) (coins : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize) :
  Result (ControlFlow (core.ops.range.Range Std.Usize) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done true)
  | some j =>
    let i3 ← 64#usize * j
    let i4 ← 64#usize * j
    let i5 ← i4 + 64#usize
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) coins { start := i3, «end» := i5 }
    let a5 ←
      keygen.KeyGen.coin_of
        {
          s :=
            { plan := p, n := i, did := a, keys := v, seeds := v1, counts := v2
            },
          i := i1,
          round := i2,
          lasting := z,
          run := z1,
          held := v3,
          dealers := v4,
          seeds := z2,
          sent := v5,
          own := a1,
          listed := v6,
          sid := a2,
          salt := a3,
          rho := a4,
          part := z3,
          sd := z4
        } j s
    let i6 ← 64#usize * j
    let i7 ← 64#usize * j
    let i8 ← i7 + 64#usize
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
        v6 { start := i6, «end» := i8 }
    let b ← Array.Insts.CoreCmpPartialEqSlice.ne core.cmp.PartialEqU8 a5 s1
    if b
    then ok (done false)
    else ok (cont iter1)

/-- [glaze_helped::keygen::{glaze_helped::keygen::KeyGen}::opened]: loop 0:
    Source: 'glaze/helped/src/keygen.rs' -/
@[rust_loop]
def _root_.glaze_helped.keygen.KeyGen.opened_loop
  (iter : core.ops.range.Range Std.Usize) (p : rows.Plan) (i : Std.Usize)
  (a : Array Std.U8 64#usize) (v : alloc.vec.Vec Std.U8)
  (v1 : alloc.vec.Vec (Std.U64 × Std.Usize)) (v2 : alloc.vec.Vec Std.Usize)
  (i1 : Std.Usize) (i2 : Std.U8)
  (z : zeroize.Zeroizing (Array Std.U8 64#usize))
  (z1 : zeroize.Zeroizing (Array Std.U8 64#usize)) (v3 : alloc.vec.Vec Std.U64)
  (v4 : alloc.vec.Vec Std.Usize)
  (z2 : zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  (v5 : alloc.vec.Vec ((alloc.vec.Vec Std.U8) × (zeroize.Zeroizing (Array
  Std.U8 32#usize)))) (a1 : Array Std.U8 64#usize) (v6 : alloc.vec.Vec Std.U8)
  (a2 : Array Std.U8 64#usize) (a3 : Array Std.U8 64#usize)
  (a4 : Array Std.U8 32#usize) (z3 : zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  (z4 : zeroize.Zeroizing (Array Std.U8 64#usize)) (coins : Slice Std.U8) :
  Result Bool
  := do
  loop
    (fun iter1 => keygen.KeyGen.opened_loop.body p i a v v1 v2 i1 i2 z z1 v3 v4
      z2 v5 a1 v6 a2 a3 a4 z3 z4 coins iter1)
    iter

/-- [glaze_helped::keygen::{glaze_helped::keygen::KeyGen}::opened]:
    Source: 'glaze/helped/src/keygen.rs' -/
@[reducible]
def _root_.glaze_helped.keygen.KeyGen.opened
  (self : keygen.KeyGen) (coins : Slice Std.U8) : Result Bool := do
  keygen.KeyGen.opened_loop { start := 0#usize, «end» := self.s.n } self.s.plan
    self.s.n self.s.did self.s.keys self.s.seeds self.s.counts self.i
    self.round self.lasting self.run self.held self.dealers self.seeds
    self.sent self.own self.listed self.sid self.salt self.rho self.part
    self.sd coins

/-- [glaze_helped::keygen::{glaze_helped::keygen::KeyGen}::toss]:
    Source: 'glaze/helped/src/keygen.rs' -/
def _root_.glaze_helped.keygen.KeyGen.toss
  (self : keygen.KeyGen) (msg : Slice Std.U8) :
  Result ((core.result.Result Unit pingo.Abort) × keygen.KeyGen)
  := do
  let r ← pingo.wire.Reader.new msg
  let others ← keygen.KeyGen.others self
  let i ← 64#usize * self.s.n
  let (r1, r2) ← pingo.wire.Reader.take r i
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i1 := alloc.vec.Vec.len others
    let i2 ← 32#usize * i1
    let (r3, r4) ← pingo.wire.Reader.take r2 i2
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let r5 ← pingo.wire.Reader.done r4
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r5
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let b ← keygen.KeyGen.opened self val
        if b
        then
          let s := alloc.vec.Vec.deref others
          let b1 ← keygen.KeyGen.agreed self s val1
          if b1
          then
            let s1 ←
              lift (Array.to_slice
                (Array.make 14#usize [
                  112#u8, 105#u8, 110#u8, 103#u8, 111#u8, 47#u8, 107#u8,
                  101#u8, 121#u8, 45#u8, 116#u8, 111#u8, 115#u8, 115#u8
                  ]))
            let s2 ← lift (Array.to_slice self.sid)
            let s3 ← lift (Array.to_slice (Array.make 2#usize [ s2, val ]))
            let x ← keygen.hash s1 s3
            let toss ← mldsa.keccak.Xof.finish x
            let (s4, to_slice_mut_back) ← lift (Array.to_slice_mut self.rho)
            let (toss1, s5) ← mldsa.keccak.Stream.squeeze toss s4
            let (s6, to_slice_mut_back1) ← lift (Array.to_slice_mut self.salt)
            let (_, s7) ← mldsa.keccak.Stream.squeeze toss1 s6
            let a := to_slice_mut_back1 s7
            let a1 := to_slice_mut_back s5
            ok (core.result.Result.Ok (), { self with salt := a, rho := a1 })
          else ok (core.result.Result.Err pingo.Abort.Test, self)
        else ok (core.result.Result.Err pingo.Abort.Test, self)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r6 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            Unit (core.convert.FromSame pingo.Abort) residual
        ok (r6, self)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r5 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame pingo.Abort) residual
      ok (r5, self)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r3 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame pingo.Abort) residual
    ok (r3, self)

/-- [glaze_helped::keygen::{glaze_helped::keygen::KeyGen}::commit]:
    Source: 'glaze/helped/src/keygen.rs' -/
def _root_.glaze_helped.keygen.KeyGen.commit
  (self : keygen.KeyGen) (msg : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) pingo.Abort) ×
    keygen.KeyGen)
  := do
  let (r, self1) ← keygen.KeyGen.toss self msg
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let r1 ← keygen.KeyGen.check self1
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let v ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          I64.Insts.ZeroizeDefaultIsZeroes)) val
      let s := alloc.vec.Vec.deref v
      let (v1, self2) ← keygen.KeyGen.bind self1 s
      ok (core.result.Result.Ok v1, self2)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame pingo.Abort) residual
      ok (r2, self1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame pingo.Abort) residual
    ok (r1, self1)

/-- [glaze_helped::keygen::{glaze_helped::keygen::KeyGen}::unseal]:
    Source: 'glaze/helped/src/keygen.rs' -/
def _root_.glaze_helped.keygen.KeyGen.unseal
  (self : keygen.KeyGen) (r : pingo.wire.Reader) (j : Std.Usize)
  (kem : Array Std.U8 64#usize) :
  Result ((core.result.Result ((alloc.vec.Vec Std.U8) × (zeroize.Zeroizing
    (Array Std.U8 32#usize))) pingo.Abort) × keygen.KeyGen × pingo.wire.Reader)
  := do
  let (r1, r2) ← pingo.wire.Reader.take r pingo.ext.KEM
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let ct1 ← alloc.slice.Slice.to_vec core.clone.CloneU8 val
    let i ← keygen.Setup.parcel self.s j self.i
    let i1 ← i - pingo.ext.KEM
    let i2 ← i1 - 32#usize
    let (r3, r4) ← pingo.wire.Reader.take r2 i2
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let r5 ← pingo.memory.copy val1
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r5
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        let i3 ← 64#usize * j
        let i4 ← 64#usize * j
        let i5 ← i4 + 64#usize
        let s ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
            Std.U8) self.listed { start := i3, «end» := i5 }
        let cm ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
        let s1 := alloc.vec.Vec.deref ct1
        let o ← pingo.ext.decaps kem s1
        let r6 ← core.option.Option.ok_or o pingo.Abort.Malformed
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r6
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue val3 =>
          let s2 ←
            lift (Array.to_slice
              (Array.make 13#usize [
                112#u8, 105#u8, 110#u8, 103#u8, 111#u8, 47#u8, 107#u8, 101#u8,
                121#u8, 45#u8, 116#u8, 97#u8, 103#u8
                ]))
          let s3 := alloc.vec.Vec.deref cm
          let s4 := alloc.vec.Vec.deref ct1
          let a ←
            zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
              (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
              U8.Insts.ZeroizeDefaultIsZeroes)) val3
          let x ← keygen.KeyGen.keyed s2 self.s.did j self.i s3 s4 a
          let s5 := alloc.vec.Vec.deref val2
          let tag ← mldsa.keccak.Xof.with x s5
          let z ← keygen.secret 32#usize tag
          let a1 ←
            zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
              (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
              U8.Insts.ZeroizeDefaultIsZeroes)) z
          let s6 ←
            core.array.Array.index (core.ops.index.IndexSlice
              (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a1 ()
          let (r7, r8) ← pingo.wire.Reader.take r4 32#usize
          let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r7
          match cf4 with
          | core.ops.control_flow.ControlFlow.Continue val4 =>
            let b ← keygen.same s6 val4
            if b
            then
              let s7 ←
                lift (Array.to_slice
                  (Array.make 13#usize [
                    112#u8, 105#u8, 110#u8, 103#u8, 111#u8, 47#u8, 107#u8,
                    101#u8, 121#u8, 45#u8, 112#u8, 97#u8, 100#u8
                    ]))
              let s8 := alloc.vec.Vec.deref cm
              let s9 := alloc.vec.Vec.deref ct1
              let a2 ←
                zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                  (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
                  U8.Insts.ZeroizeDefaultIsZeroes)) val3
              let x1 ← keygen.KeyGen.keyed s7 self.s.did j self.i s8 s9 a2
              let pad ← mldsa.keccak.Xof.finish x1
              let s10 := alloc.vec.Vec.deref self.dealers
              let s11 := alloc.vec.Vec.deref val2
              let (v, deref_mut_back) ←
                zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
                  (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
                  U8.Insts.ZeroizeDefaultIsZeroes)) self.seeds
              let (s12, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v)
              let (_, s13) ← keygen.unpad s10 j s11 pad s12
              let v1 := deref_mut_back1 s13
              let z1 := deref_mut_back v1
              ok (core.result.Result.Ok (ct1, val3), { self with seeds := z1 },
                r8)
            else ok (core.result.Result.Err pingo.Abort.Test, self, r8)
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r9 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                ((alloc.vec.Vec Std.U8) × (zeroize.Zeroizing (Array Std.U8
                32#usize))) (core.convert.FromSame pingo.Abort) residual
            ok (r9, self, r8)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r7 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              ((alloc.vec.Vec Std.U8) × (zeroize.Zeroizing (Array Std.U8
              32#usize))) (core.convert.FromSame pingo.Abort) residual
          ok (r7, self, r4)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r6 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            ((alloc.vec.Vec Std.U8) × (zeroize.Zeroizing (Array Std.U8
            32#usize))) (core.convert.FromSame pingo.Abort) residual
        ok (r6, self, r4)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r5 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          ((alloc.vec.Vec Std.U8) × (zeroize.Zeroizing (Array Std.U8
          32#usize))) (core.convert.FromSame pingo.Abort) residual
      ok (r5, self, r4)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r3 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        ((alloc.vec.Vec Std.U8) × (zeroize.Zeroizing (Array Std.U8 32#usize)))
        (core.convert.FromSame pingo.Abort) residual
    ok (r3, self, r2)

/-- [glaze_helped::keygen::{glaze_helped::keygen::KeyGen}::unseal_all]: loop body 0:
    Source: 'glaze/helped/src/keygen.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.keygen.KeyGen.unseal_all_loop.body
  (others : Slice Std.Usize) (kem : Array Std.U8 64#usize)
  (iter : core.ops.range.Range Std.Usize) (self : keygen.KeyGen)
  (r : pingo.wire.Reader)
  (got : alloc.vec.Vec ((alloc.vec.Vec Std.U8) × (zeroize.Zeroizing (Array
  Std.U8 32#usize)))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × keygen.KeyGen ×
    pingo.wire.Reader × (alloc.vec.Vec ((alloc.vec.Vec Std.U8) ×
    (zeroize.Zeroizing (Array Std.U8 32#usize))))) ((core.result.Result
    (alloc.vec.Vec ((alloc.vec.Vec Std.U8) × (zeroize.Zeroizing (Array Std.U8
    32#usize)))) pingo.Abort) × keygen.KeyGen × pingo.wire.Reader))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok got, self, r))
  | some a =>
    let i ← Slice.index_usize others a
    let (r1, self1, r2) ← keygen.KeyGen.unseal self r i kem
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let got1 ← alloc.vec.Vec.push got val
      ok (cont (iter1, self1, r2, got1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r3 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec ((alloc.vec.Vec Std.U8) × (zeroize.Zeroizing (Array
          Std.U8 32#usize)))) (core.convert.FromSame pingo.Abort) residual
      ok (done (r3, self1, r2))

/-- [glaze_helped::keygen::{glaze_helped::keygen::KeyGen}::unseal_all]: loop 0:
    Source: 'glaze/helped/src/keygen.rs' -/
@[rust_loop]
def _root_.glaze_helped.keygen.KeyGen.unseal_all_loop
  (iter : core.ops.range.Range Std.Usize) (self : keygen.KeyGen)
  (r : pingo.wire.Reader) (others : Slice Std.Usize)
  (kem : Array Std.U8 64#usize)
  (got : alloc.vec.Vec ((alloc.vec.Vec Std.U8) × (zeroize.Zeroizing (Array
  Std.U8 32#usize)))) :
  Result ((core.result.Result (alloc.vec.Vec ((alloc.vec.Vec Std.U8) ×
    (zeroize.Zeroizing (Array Std.U8 32#usize)))) pingo.Abort) × keygen.KeyGen
    × pingo.wire.Reader)
  := do
  loop
    (fun (iter1, self1, r1, got1) => keygen.KeyGen.unseal_all_loop.body others
      kem iter1 self1 r1 got1)
    (iter, self, r, got)

/-- [glaze_helped::keygen::{glaze_helped::keygen::KeyGen}::unseal_all]:
    Source: 'glaze/helped/src/keygen.rs' -/
def _root_.glaze_helped.keygen.KeyGen.unseal_all
  (self : keygen.KeyGen) (r : pingo.wire.Reader) (others : Slice Std.Usize)
  (kem : Array Std.U8 64#usize) :
  Result ((core.result.Result (alloc.vec.Vec ((alloc.vec.Vec Std.U8) ×
    (zeroize.Zeroizing (Array Std.U8 32#usize)))) pingo.Abort) × keygen.KeyGen
    × pingo.wire.Reader)
  := do
  let i := Slice.len others
  let got :=
    alloc.vec.Vec.with_capacity ((alloc.vec.Vec Std.U8) × (zeroize.Zeroizing
      (Array Std.U8 32#usize))) i
  let i1 := Slice.len others
  keygen.KeyGen.unseal_all_loop { start := 0#usize, «end» := i1 } self r others
    kem got

/-- [glaze_helped::keygen::{glaze_helped::keygen::KeyGen}::list]:
    Source: 'glaze/helped/src/keygen.rs' -/
def _root_.glaze_helped.keygen.KeyGen.list
  (self : keygen.KeyGen) (r : pingo.wire.Reader) :
  Result ((core.result.Result Unit pingo.Abort) × keygen.KeyGen ×
    pingo.wire.Reader)
  := do
  let i ← 64#usize * self.s.n
  let (r1, r2) ← pingo.wire.Reader.take r i
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 val
    let i1 ← 64#usize * self.i
    let i2 ← 64#usize * self.i
    let i3 ← i2 + 64#usize
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) v
        { start := i1, «end» := i3 }
    let b ←
      Slice.Insts.CoreCmpPartialEqArray.eq core.cmp.PartialEqU8 s self.own
    if b
    then ok (core.result.Result.Ok (), { self with listed := v }, r2)
    else
      ok (core.result.Result.Err pingo.Abort.Refused,
        { self with listed := v }, r2)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r3 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame pingo.Abort) residual
    ok (r3, self, r2)

/-- [glaze_helped::keygen::{glaze_helped::keygen::KeyGen}::compare]: loop body 0:
    Source: 'glaze/helped/src/keygen.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.keygen.KeyGen.compare_loop.body
  (p : rows.Plan) (i : Std.Usize) (a : Array Std.U8 64#usize)
  (v : alloc.vec.Vec Std.U8) (v1 : alloc.vec.Vec (Std.U64 × Std.Usize))
  (v2 : alloc.vec.Vec Std.Usize) (i1 : Std.Usize) (i2 : Std.U8)
  (z : zeroize.Zeroizing (Array Std.U8 64#usize))
  (z1 : zeroize.Zeroizing (Array Std.U8 64#usize)) (v3 : alloc.vec.Vec Std.U64)
  (v4 : alloc.vec.Vec Std.Usize)
  (z2 : zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  (v5 : alloc.vec.Vec ((alloc.vec.Vec Std.U8) × (zeroize.Zeroizing (Array
  Std.U8 32#usize)))) (a1 : Array Std.U8 64#usize) (v6 : alloc.vec.Vec Std.U8)
  (a2 : Array Std.U8 64#usize) (a3 : Array Std.U8 64#usize)
  (a4 : Array Std.U8 32#usize) (z3 : zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  (z4 : zeroize.Zeroizing (Array Std.U8 64#usize)) (i3 : Std.Usize)
  (others : alloc.vec.Vec Std.Usize)
  (got : alloc.vec.Vec ((alloc.vec.Vec Std.U8) × (zeroize.Zeroizing (Array
  Std.U8 32#usize)))) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some a5 =>
    let i4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        others a5
    let i5 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        others a5
    let p1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        ((alloc.vec.Vec Std.U8) × (zeroize.Zeroizing (Array Std.U8 32#usize))))
        got a5
    let x ←
      keygen.KeyGen.same_of
        {
          s :=
            { plan := p, n := i, did := a, keys := v, seeds := v1, counts := v2
            },
          i := i1,
          round := i2,
          lasting := z,
          run := z1,
          held := v3,
          dealers := v4,
          seeds := z2,
          sent := v5,
          own := a1,
          listed := v6,
          sid := a2,
          salt := a3,
          rho := a4,
          part := z3,
          sd := z4
        } i3 i4 i5 p1
    let a6 ← mldsa.keccak.Xof.digest32 x
    let s ← lift (Array.to_slice a6)
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
    ok (cont (iter1, out1))

/-- [glaze_helped::keygen::{glaze_helped::keygen::KeyGen}::compare]: loop 0:
    Source: 'glaze/helped/src/keygen.rs' -/
@[rust_loop]
def _root_.glaze_helped.keygen.KeyGen.compare_loop
  (iter : core.ops.range.Range Std.Usize) (p : rows.Plan) (i : Std.Usize)
  (a : Array Std.U8 64#usize) (v : alloc.vec.Vec Std.U8)
  (v1 : alloc.vec.Vec (Std.U64 × Std.Usize)) (v2 : alloc.vec.Vec Std.Usize)
  (i1 : Std.Usize) (i2 : Std.U8)
  (z : zeroize.Zeroizing (Array Std.U8 64#usize))
  (z1 : zeroize.Zeroizing (Array Std.U8 64#usize)) (v3 : alloc.vec.Vec Std.U64)
  (v4 : alloc.vec.Vec Std.Usize)
  (z2 : zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  (v5 : alloc.vec.Vec ((alloc.vec.Vec Std.U8) × (zeroize.Zeroizing (Array
  Std.U8 32#usize)))) (a1 : Array Std.U8 64#usize) (v6 : alloc.vec.Vec Std.U8)
  (a2 : Array Std.U8 64#usize) (a3 : Array Std.U8 64#usize)
  (a4 : Array Std.U8 32#usize) (z3 : zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  (z4 : zeroize.Zeroizing (Array Std.U8 64#usize)) (i3 : Std.Usize)
  (others : alloc.vec.Vec Std.Usize)
  (got : alloc.vec.Vec ((alloc.vec.Vec Std.U8) × (zeroize.Zeroizing (Array
  Std.U8 32#usize)))) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => keygen.KeyGen.compare_loop.body p i a v v1 v2 i1 i2 z
      z1 v3 v4 z2 v5 a1 v6 a2 a3 a4 z3 z4 i3 others got iter1 out1)
    (iter, out)

/-- [glaze_helped::keygen::{glaze_helped::keygen::KeyGen}::compare]:
    Source: 'glaze/helped/src/keygen.rs' -/
def _root_.glaze_helped.keygen.KeyGen.compare
  (self : keygen.KeyGen) (msg : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) pingo.Abort) ×
    keygen.KeyGen)
  := do
  let r ← pingo.wire.Reader.new msg
  let others ← keygen.KeyGen.others self
  let (r1, self1, r2) ← keygen.KeyGen.list self r
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let s ←
      lift (Array.to_slice
        (Array.make 15#usize [
          112#u8, 105#u8, 110#u8, 103#u8, 111#u8, 47#u8, 101#u8, 110#u8,
          114#u8, 111#u8, 108#u8, 45#u8, 107#u8, 101#u8, 109#u8
          ]))
    let a ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 64#usize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) self1.lasting
    let s1 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a ()
    let s2 ← lift (Array.to_slice (Array.make 1#usize [ s1 ]))
    let x ← keygen.hash s s2
    let kem ← keygen.secret 64#usize x
    let s3 := alloc.vec.Vec.deref others
    let a1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 64#usize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) kem
    let (r3, self2, r4) ← keygen.KeyGen.unseal_all self1 r2 s3 a1
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let r5 ← pingo.wire.Reader.done r4
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r5
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let s4 ←
          lift (Array.to_slice
            (Array.make 14#usize [
              112#u8, 105#u8, 110#u8, 103#u8, 111#u8, 47#u8, 107#u8, 101#u8,
              121#u8, 45#u8, 118#u8, 105#u8, 101#u8, 119#u8
              ]))
        let s5 ← lift (Array.to_slice self2.s.did)
        let s6 := alloc.vec.Vec.deref self2.listed
        let s7 ← lift (Array.to_slice (Array.make 2#usize [ s5, s6 ]))
        let x1 ← keygen.hash s4 s7
        let a2 ← mldsa.keccak.Xof.digest64 x1
        let z ←
          keygen.KeyGen.draw 64#usize { self2 with sid := a2 } 0#u8 0#usize
        let a3 ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
            (Array.Insts.ZeroizeZeroize 64#usize (zeroize.Zeroize.Blanket
            U8.Insts.ZeroizeDefaultIsZeroes)) z
        let s8 ← lift (Array.to_slice a3)
        let out ← alloc.slice.Slice.to_vec core.clone.CloneU8 s8
        let i := alloc.vec.Vec.len others
        let out1 ←
          keygen.KeyGen.compare_loop { start := 0#usize, «end» := i }
            self2.s.plan self2.s.n self2.s.did self2.s.keys self2.s.seeds
            self2.s.counts self2.i self2.round self2.lasting self2.run
            self2.held self2.dealers self2.seeds self2.sent self2.own
            self2.listed a2 self2.salt self2.rho self2.part self2.sd 
            self.i others val out
        ok (core.result.Result.Ok out1, { self2 with sid := a2 })
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r6 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec Std.U8) (core.convert.FromSame pingo.Abort) residual
        ok (r6, self2)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r5 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame pingo.Abort) residual
      ok (r5, self2)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r3 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame pingo.Abort) residual
    ok (r3, self1)

/-- [glaze_helped::keygen::{glaze_helped::keygen::KeyGen}::reply]:
    Source: 'glaze/helped/src/keygen.rs' -/
def _root_.glaze_helped.keygen.KeyGen.reply
  (self : keygen.KeyGen) (msg : Slice Std.U8) :
  Result (core.result.Result keygen.Next pingo.Abort)
  := do
  match self.round with
  | 1#uscalar =>
    let (r, self1) ← keygen.KeyGen.compare self msg
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let i ← self1.round + 1#u8
      ok (core.result.Result.Ok (keygen.Next.Send { self1 with round := i }
        val))
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        keygen.Next (core.convert.FromSame pingo.Abort) residual
  | 2#uscalar =>
    let (r, self1) ← keygen.KeyGen.commit self msg
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let i ← self1.round + 1#u8
      ok (core.result.Result.Ok (keygen.Next.Send { self1 with round := i }
        val))
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        keygen.Next (core.convert.FromSame pingo.Abort) residual
  | 3#uscalar =>
    let (r, self1) ← keygen.KeyGen.open self msg
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let i ← self1.round + 1#u8
      ok (core.result.Result.Ok (keygen.Next.Send { self1 with round := i }
        val))
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        keygen.Next (core.convert.FromSame pingo.Abort) residual
  | _ =>
    let r ← keygen.KeyGen.certify self msg
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let (kid, record, sig) := val
      let v ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes)) self.seeds
      let s := alloc.vec.Vec.deref v
      let tag ← keygen.tag kid self.i s
      let i := alloc.vec.Vec.len record
      let i1 ← 2#usize + i
      let v1 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes)) self.seeds
      let i2 := alloc.vec.Vec.len v1
      let i3 ← i1 + i2
      let len ← i3 + 32#usize
      let r1 ← pingo.memory.space Std.U8 len
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let stored ←
          zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
            (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) val1
        let (v2, deref_mut_back) ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
            (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
            U8.Insts.ZeroizeDefaultIsZeroes)) stored
        let a ← keygen.number self.i
        let s1 ← lift (Array.to_slice a)
        let v3 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v2 s1
        let stored1 := deref_mut_back v3
        let (v4, deref_mut_back1) ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
            (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
            U8.Insts.ZeroizeDefaultIsZeroes)) stored1
        let s2 := alloc.vec.Vec.deref record
        let v5 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v4 s2
        let stored2 := deref_mut_back1 v5
        let (v6, deref_mut_back2) ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
            (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
            U8.Insts.ZeroizeDefaultIsZeroes)) stored2
        let v7 ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
            (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
            U8.Insts.ZeroizeDefaultIsZeroes)) self.seeds
        let s3 := alloc.vec.Vec.deref v7
        let v8 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v6 s3
        let stored3 := deref_mut_back2 v8
        let (v9, deref_mut_back3) ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
            (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
            U8.Insts.ZeroizeDefaultIsZeroes)) stored3
        let a1 ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
            (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
            U8.Insts.ZeroizeDefaultIsZeroes)) tag
        let s4 ←
          core.array.Array.index (core.ops.index.IndexSlice
            (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a1 ()
        let v10 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v9 s4
        let stored4 := deref_mut_back3 v10
        ok (core.result.Result.Ok (keygen.Next.Certify record stored4 sig))
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          keygen.Next (core.convert.FromSame pingo.Abort) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        keygen.Next (core.convert.FromSame pingo.Abort) residual

/-- [glaze_helped::keygen::{glaze_helped::keygen::Relay}::new]:
    Source: 'glaze/helped/src/keygen.rs' -/
def _root_.glaze_helped.keygen.Relay.new
  (description : Slice Std.U8) :
  Result (core.result.Result keygen.Relay pingo.Abort)
  := do
  let r ← keygen.Setup.read description
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let r1 ← keygen.Setup.deal val
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      ok (core.result.Result.Ok { s := val1, round := 0#usize })
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        keygen.Relay (core.convert.FromSame pingo.Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      keygen.Relay (core.convert.FromSame pingo.Abort) residual

/-- [glaze_helped::keygen::{glaze_helped::keygen::Relay}::single]:
    Source: 'glaze/helped/src/keygen.rs' -/
def _root_.glaze_helped.keygen.Relay.single
  (self : keygen.Relay) (i : Std.Usize) (j : Std.Usize) :
  Result Std.Usize
  := do
  if self.round = 0#usize
  then keygen.Setup.parcel self.s i j
  else ok 32#usize

/-- [glaze_helped::keygen::{glaze_helped::keygen::Relay}::singles]: loop body 0:
    Source: 'glaze/helped/src/keygen.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.keygen.Relay.singles_loop.body
  (self : keygen.Relay) (i : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (r : pingo.wire.Reader) (each : Slice (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × pingo.wire.Reader ×
    (Slice (alloc.vec.Vec Std.U8))) ((core.result.Result Unit pingo.Abort) ×
    pingo.wire.Reader × (Slice (alloc.vec.Vec Std.U8))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok (), r, each))
  | some j =>
    if j != i
    then
      if self.round < 2#usize
      then
        let (v, index_mut_back) ← Slice.index_mut_usize each j
        let i1 ← keygen.Relay.single self i j
        let (r1, r2) ← pingo.wire.Reader.take r i1
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
        match cf with
        | core.ops.control_flow.ControlFlow.Continue val =>
          let (r3, v1) ← keygen.append v val
          let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
          match cf1 with
          | core.ops.control_flow.ControlFlow.Continue _ =>
            let s := index_mut_back v1
            ok (cont (iter1, r2, s))
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r4 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                Unit (core.convert.FromSame pingo.Abort) residual
            let each1 := index_mut_back v1
            ok (done (r4, r2, each1))
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r3 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              Unit (core.convert.FromSame pingo.Abort) residual
          let each1 := index_mut_back v
          ok (done (r3, r2, each1))
      else ok (cont (iter1, r, each))
    else ok (cont (iter1, r, each))

/-- [glaze_helped::keygen::{glaze_helped::keygen::Relay}::singles]: loop 0:
    Source: 'glaze/helped/src/keygen.rs' -/
@[rust_loop]
def _root_.glaze_helped.keygen.Relay.singles_loop
  (iter : core.ops.range.Range Std.Usize) (self : keygen.Relay) (i : Std.Usize)
  (r : pingo.wire.Reader) (each : Slice (alloc.vec.Vec Std.U8)) :
  Result ((core.result.Result Unit pingo.Abort) × pingo.wire.Reader × (Slice
    (alloc.vec.Vec Std.U8)))
  := do
  loop
    (fun (iter1, r1, each1) => keygen.Relay.singles_loop.body self i iter1 r1
      each1)
    (iter, r, each)

/-- [glaze_helped::keygen::{glaze_helped::keygen::Relay}::singles]:
    Source: 'glaze/helped/src/keygen.rs' -/
def _root_.glaze_helped.keygen.Relay.singles
  (self : keygen.Relay) (i : Std.Usize) (r : pingo.wire.Reader)
  (each : Slice (alloc.vec.Vec Std.U8)) :
  Result ((core.result.Result Unit pingo.Abort) × pingo.wire.Reader × (Slice
    (alloc.vec.Vec Std.U8)))
  := do
  let i1 := Slice.len each
  keygen.Relay.singles_loop { start := 0#usize, «end» := i1 } self i r each

/-- [glaze_helped::keygen::{glaze_helped::keygen::Relay}::sort]:
    Source: 'glaze/helped/src/keygen.rs' -/
def _root_.glaze_helped.keygen.Relay.sort
  (self : keygen.Relay) (i : Std.Usize) (msg : Slice Std.U8)
  (common : alloc.vec.Vec Std.U8) (each : Slice (alloc.vec.Vec Std.U8)) :
  Result ((core.result.Result Unit pingo.Abort) × (alloc.vec.Vec Std.U8) ×
    (Slice (alloc.vec.Vec Std.U8)))
  := do
  let r ← pingo.wire.Reader.new msg
  let i1 ← keygen.Setup.part self.s
  let i2 ← 64#usize + i1
  let i3 ←
    Array.index_usize
      (Array.make 5#usize [
        64#usize, 64#usize, i2, 64#usize, pingo.ext.SIGNATURE
        ]) self.round
  let (r1, r2) ← pingo.wire.Reader.take r i3
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (r3, common1) ← keygen.append common val
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let (r4, r5, each1) ← keygen.Relay.singles self i r2 each
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r4
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let r6 ← pingo.wire.Reader.done r5
        ok (r6, common1, each1)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r6 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            Unit (core.convert.FromSame pingo.Abort) residual
        ok (r6, common1, each1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r4 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame pingo.Abort) residual
      ok (r4, common1, each)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r3 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame pingo.Abort) residual
    ok (r3, common, each)

/-- [glaze_helped::keygen::{glaze_helped::keygen::Relay}::sort_all]: loop body 0:
    Source: 'glaze/helped/src/keygen.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.keygen.Relay.sort_all_loop.body
  (self : keygen.Relay) (messages : Slice (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize) (common : alloc.vec.Vec Std.U8)
  (each : Slice (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8) × (Slice (alloc.vec.Vec Std.U8))) ((core.result.Result Unit
    pingo.Abort) × (alloc.vec.Vec Std.U8) × (Slice (alloc.vec.Vec Std.U8))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok (), common, each))
  | some i =>
    let v ← Slice.index_usize messages i
    let s := alloc.vec.Vec.deref v
    let (r, common1, each1) ← keygen.Relay.sort self i s common each
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      ok (cont (iter1, common1, each1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame pingo.Abort) residual
      ok (done (r1, common1, each1))

/-- [glaze_helped::keygen::{glaze_helped::keygen::Relay}::sort_all]: loop 0:
    Source: 'glaze/helped/src/keygen.rs' -/
@[rust_loop]
def _root_.glaze_helped.keygen.Relay.sort_all_loop
  (iter : core.ops.range.Range Std.Usize) (self : keygen.Relay)
  (messages : Slice (alloc.vec.Vec Std.U8)) (common : alloc.vec.Vec Std.U8)
  (each : Slice (alloc.vec.Vec Std.U8)) :
  Result ((core.result.Result Unit pingo.Abort) × (alloc.vec.Vec Std.U8) ×
    (Slice (alloc.vec.Vec Std.U8)))
  := do
  loop
    (fun (iter1, common1, each1) => keygen.Relay.sort_all_loop.body self
      messages iter1 common1 each1)
    (iter, common, each)

/-- [glaze_helped::keygen::{glaze_helped::keygen::Relay}::sort_all]:
    Source: 'glaze/helped/src/keygen.rs' -/
def _root_.glaze_helped.keygen.Relay.sort_all
  (self : keygen.Relay) (messages : Slice (alloc.vec.Vec Std.U8))
  (common : alloc.vec.Vec Std.U8) (each : Slice (alloc.vec.Vec Std.U8)) :
  Result ((core.result.Result Unit pingo.Abort) × (alloc.vec.Vec Std.U8) ×
    (Slice (alloc.vec.Vec Std.U8)))
  := do
  let i := Slice.len messages
  keygen.Relay.sort_all_loop { start := 0#usize, «end» := i } self messages
    common each

/-- [glaze_helped::keygen::{glaze_helped::keygen::Relay}::replies]: loop body 0:
    Source: 'glaze/helped/src/keygen.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.keygen.Relay.replies_loop.body
  (common : Slice Std.U8) (each : Slice (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8))) (core.result.Result (alloc.vec.Vec (alloc.vec.Vec
    Std.U8)) pingo.Abort))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok out))
  | some j =>
    let i := Slice.len common
    let v ← Slice.index_usize each j
    let i1 := alloc.vec.Vec.len v
    let i2 ← i + i1
    let r ← pingo.memory.space Std.U8 i2
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let val1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 val common
      let v1 ← Slice.index_usize each j
      let s := alloc.vec.Vec.deref v1
      let val2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 val1 s
      let out1 ← alloc.vec.Vec.push out val2
      ok (cont (iter1, out1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec (alloc.vec.Vec Std.U8)) (core.convert.FromSame
          pingo.Abort) residual
      ok (done r1)

/-- [glaze_helped::keygen::{glaze_helped::keygen::Relay}::replies]: loop 0:
    Source: 'glaze/helped/src/keygen.rs' -/
@[rust_loop]
def _root_.glaze_helped.keygen.Relay.replies_loop
  (iter : core.ops.range.Range Std.Usize) (common : Slice Std.U8)
  (each : Slice (alloc.vec.Vec Std.U8))
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (core.result.Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
    pingo.Abort)
  := do
  loop
    (fun (iter1, out1) => keygen.Relay.replies_loop.body common each iter1
      out1)
    (iter, out)

/-- [glaze_helped::keygen::{glaze_helped::keygen::Relay}::replies]:
    Source: 'glaze/helped/src/keygen.rs' -/
def _root_.glaze_helped.keygen.Relay.replies
  (common : Slice Std.U8) (each : Slice (alloc.vec.Vec Std.U8)) :
  Result (core.result.Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
    pingo.Abort)
  := do
  let i := Slice.len each
  let r ← pingo.memory.space (alloc.vec.Vec Std.U8) i
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i1 := Slice.len each
    keygen.Relay.replies_loop { start := 0#usize, «end» := i1 } common each val
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (alloc.vec.Vec (alloc.vec.Vec Std.U8)) (core.convert.FromSame
      pingo.Abort) residual

/-- [glaze_helped::keygen::{glaze_helped::keygen::Relay}::round]:
    Source: 'glaze/helped/src/keygen.rs' -/
def _root_.glaze_helped.keygen.Relay.impl.round
  (self : keygen.Relay) (messages : Slice (alloc.vec.Vec Std.U8)) :
  Result ((core.result.Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
    pingo.Abort) × keygen.Relay)
  := do
  let i := Slice.len messages
  if i != self.s.n
  then ok (core.result.Result.Err pingo.Abort.Refused, self)
  else
    if self.round >= 5#usize
    then ok (core.result.Result.Err pingo.Abort.Refused, self)
    else
      let r ←
        pingo.memory.zeros (core.clone.CloneallocvecVec core.clone.CloneU8)
          self.s.n (alloc.vec.Vec.new Std.U8)
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut val)
        let (r1, common, s1) ←
          keygen.Relay.sort_all self messages (alloc.vec.Vec.new Std.U8) s
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          let s2 := alloc.vec.Vec.deref common
          let val1 := deref_mut_back s1
          let s3 := alloc.vec.Vec.deref val1
          let r2 ← keygen.Relay.replies s2 s3
          let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
          match cf2 with
          | core.ops.control_flow.ControlFlow.Continue val2 =>
            let i1 ← self.round + 1#usize
            ok (core.result.Result.Ok val2, { self with round := i1 })
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r3 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                (alloc.vec.Vec (alloc.vec.Vec Std.U8)) (core.convert.FromSame
                pingo.Abort) residual
            ok (r3, self)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r2 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (alloc.vec.Vec (alloc.vec.Vec Std.U8)) (core.convert.FromSame
              pingo.Abort) residual
          ok (r2, self)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r1 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec (alloc.vec.Vec Std.U8)) (core.convert.FromSame
            pingo.Abort) residual
        ok (r1, self)

end glaze_helped
