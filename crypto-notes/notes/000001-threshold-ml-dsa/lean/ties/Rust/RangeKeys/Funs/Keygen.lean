-- Written by code/translate.sh from the crate range-keys. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.RangeKeys.Types
import Rust.RangeKeys.Models
import Rust.RangeKeys.Ext
import Rust.RangeKeys.Funs.Card
import Rust.RangeKeys.Funs.Deal
import Rust.RangeKeys.Funs.Echo
import Rust.RangeKeys.Funs.Lot
import Rust.RangeKeys.Funs.Shape
import Rust.RangeKeys.Funs.Share
import Rust.RangeKeys.Funs.Signer
import Rust.RangeKeys.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace range_keys

variable [X : Ext]

/-- [range_keys::keygen::JOIN]
    Source: 'range-keys/src/keygen.rs' -/
@[global_simps, irreducible]
def _root_.range_keys.keygen.JOIN : Array Std.U8 15#usize :=
  Array.make 15#usize [
    114#u8, 97#u8, 110#u8, 103#u8, 101#u8, 45#u8, 107#u8, 101#u8, 121#u8,
    115#u8, 47#u8, 106#u8, 111#u8, 105#u8, 110#u8
    ]

/-- [range_keys::keygen::COMPLAINT]
    Source: 'range-keys/src/keygen.rs' -/
@[global_simps, irreducible] def _root_.range_keys.keygen.COMPLAINT : Std.U8 := 2#u8

/-- [range_keys::keygen::spot_values]: loop body 0:
    Source: 'range-keys/src/keygen.rs' -/
@[rust_loop_body]
def _root_.range_keys.keygen.spot_values_loop0.body
  (points : Slice Std.U32) (spare : alloc.vec.Vec Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        spare j
    let i1 ← shape.LOT
    let i2 ← i1 * i
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        spare j
    let i4 ← shape.LOT
    let i5 ← i4 * i3
    let i6 ← i5 + shape.SEED
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U32) points { start := i2, «end» := i6 }
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU32 out s
    ok (cont (iter1, out1))

/-- [range_keys::keygen::spot_values]: loop 0:
    Source: 'range-keys/src/keygen.rs' -/
@[rust_loop]
def _root_.range_keys.keygen.spot_values_loop0
  (iter : core.ops.range.Range Std.Usize) (points : Slice Std.U32)
  (out : alloc.vec.Vec Std.U32) (spare : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1) => keygen.spot_values_loop0.body points spare iter1
      out1)
    (iter, out)

/-- [range_keys::keygen::spot_values]: loop body 1:
    Source: 'range-keys/src/keygen.rs' -/
@[rust_loop_body]
def _root_.range_keys.keygen.spot_values_loop1.body
  (points : Slice Std.U32) (spare : alloc.vec.Vec Std.Usize)
  (weights : alloc.vec.Vec Std.U32) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some r =>
    let s := alloc.vec.Vec.deref spare
    let s1 := alloc.vec.Vec.deref weights
    let i ← share.score points s shape.SEED s1 r
    let out1 ← alloc.vec.Vec.push out i
    ok (cont (iter1, out1))

/-- [range_keys::keygen::spot_values]: loop 1:
    Source: 'range-keys/src/keygen.rs' -/
@[rust_loop]
def _root_.range_keys.keygen.spot_values_loop1
  (iter : core.ops.range.Range Std.Usize) (points : Slice Std.U32)
  (out : alloc.vec.Vec Std.U32) (spare : alloc.vec.Vec Std.Usize)
  (weights : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1) => keygen.spot_values_loop1.body points spare weights
      iter1 out1)
    (iter, out)

/-- [range_keys::keygen::spot_values]:
    Source: 'range-keys/src/keygen.rs' -/
def _root_.range_keys.keygen.spot_values
  (group : shape.Group) (shape1 : shape.Shape) (deal1 : Array Std.U8 64#usize)
  (dealer : Std.U8) (points : Slice Std.U32) (out : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  let s ← lot.sort group shape1 deal1 dealer
  let i := alloc.vec.Vec.len s.spare
  let out1 ←
    keygen.spot_values_loop0 { start := 0#usize, «end» := i } points out
      s.spare
  let i1 := alloc.vec.Vec.len s.spare
  let i2 ← share.weight_count shape.SPOT_TESTS i1
  let weights ← label.spot deal1 dealer i2
  keygen.spot_values_loop1 { start := 0#usize, «end» := shape.SPOT_TESTS }
    points out1 s.spare weights

/-- [range_keys::keygen::public_key]:
    Source: 'range-keys/src/keygen.rs' -/
def _root_.range_keys.keygen.public_key
  (group : shape.Group) (t : Array (Array Std.U32 256#usize) 6#usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let pk ← alloc.vec.from_elem core.clone.CloneU8 0#u8 nilas.suite.PK_LEN
  let (s, _) ← lift (Array.to_slice_mut t)
  let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut pk)
  let (_, s2) ←
    mldsa.sign.split_public mldsa.params.Set.MlDsa65 group.basis.rho s s1
  ok (deref_mut_back s2)

/-- [range_keys::keygen::GOOD]
    Source: 'range-keys/src/keygen.rs' -/
@[global_simps, irreducible] def _root_.range_keys.keygen.GOOD : Std.U8 := 0#u8

/-- [range_keys::keygen::MISSING]
    Source: 'range-keys/src/keygen.rs' -/
@[global_simps, irreducible] def _root_.range_keys.keygen.MISSING : Std.U8 := 1#u8

/-- [range_keys::keygen::sign]:
    Source: 'range-keys/src/keygen.rs' -/
def _root_.range_keys.keygen.sign
  (identity : nilas.certificate.Identity) (ctx : Slice Std.U8)
  (message : Slice Std.U8) (rnd : Array Std.U8 32#usize) :
  Result (core.result.Result (alloc.vec.Vec Std.U8) Abort)
  := do
  let r ← nilas.certificate.Identity.sign identity ctx message rnd
  match r with
  | core.result.Result.Ok signature => ok (core.result.Result.Ok signature)
  | core.result.Result.Err _ => ok (core.result.Result.Err Abort.Identity)

/-- [range_keys::keygen::{range_keys::keygen::Identity}::from_seed]:
    Source: 'range-keys/src/keygen.rs' -/
def _root_.range_keys.keygen.Identity.from_seed
  (set : mldsa.params.Set) (seed : Array Std.U8 32#usize) :
  Result (Option keygen.Identity)
  := do
  let o ← nilas.certificate.Identity.from_seed set seed
  match o with
  | none => ok none
  | some key => ok (some key)

/-- [range_keys::keygen::{range_keys::keygen::Identity}::public_key]:
    Source: 'range-keys/src/keygen.rs' -/
def _root_.range_keys.keygen.Identity.public_key
  (self : keygen.Identity) : Result (Slice Std.U8) := do
  nilas.certificate.Identity.public_key self

/-- [range_keys::keygen::{range_keys::keygen::Identity}::sign]:
    Source: 'range-keys/src/keygen.rs' -/
def _root_.range_keys.keygen.Identity.sign
  (self : keygen.Identity) (ctx : Slice Std.U8) (message : Slice Std.U8)
  (rnd : Array Std.U8 32#usize) :
  Result (core.result.Result (alloc.vec.Vec Std.U8) Abort)
  := do
  let s ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) keygen.JOIN ()
  let b ← core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 ctx s
  if b
  then ok (core.result.Result.Err Abort.Identity)
  else
    let s1 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeFullSlice Std.U8)) card.VOUCH ()
    let b1 ← core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 ctx s1
    if b1
    then ok (core.result.Result.Err Abort.Identity)
    else keygen.sign self ctx message rnd

/-- [range_keys::keygen::one_time]:
    Source: 'range-keys/src/keygen.rs' -/
def _root_.range_keys.keygen.one_time
  (seed : Slice Std.U8) :
  Result (core.result.Result nilas.certificate.Identity Abort)
  := do
  let copy ← nilas.commit.salt_from seed 0#usize
  let key ← nilas.certificate.Identity.from_seed mldsa.params.Set.MlDsa87 copy
  let _ ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) copy
  match key with
  | none => ok (core.result.Result.Err Abort.Identity)
  | some key1 => ok (core.result.Result.Ok key1)

/-- [range_keys::keygen::hello]:
    Source: 'range-keys/src/keygen.rs' -/
def _root_.range_keys.keygen.hello
  (group : shape.Group) (me : Std.Usize) (seed : Array Std.U8 64#usize)
  (lasting : Array Std.U8 32#usize) :
  Result (core.result.Result (keygen.Greeted × (alloc.vec.Vec Std.U8)) Abort)
  := do
  if me < 1#usize
  then ok (core.result.Result.Err Abort.Identity)
  else
    if me > group.n
    then ok (core.result.Result.Err Abort.Identity)
    else
      let i ← lift (UScalar.cast .U8 me)
      let v ← label.once_seed seed lasting group.list.hash i
      let once ←
        zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
          (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v
      let v1 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes)) once
      let s := alloc.vec.Vec.deref v1
      let r ← keygen.one_time s
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let s1 ← nilas.certificate.Identity.public_key val
        let life ← label.key s1
        let a ← shape.Group.name group
        let s2 ← lift (Array.to_slice life)
        let v2 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s2
        ok (core.result.Result.Ok ({ group := a, me, life, once }, v2))
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (keygen.Greeted × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
          Abort) residual

/-- [range_keys::keygen::{range_keys::keygen::Joined}::to_sign]:
    Source: 'range-keys/src/keygen.rs' -/
def _root_.range_keys.keygen.Joined.to_sign
  (self : keygen.Joined) : Result (Array Std.U8 64#usize) := do
  let i ← lift (UScalar.cast .U8 self.me)
  let s := alloc.vec.Vec.deref self.keys
  label.join self.sid i s

/-- [range_keys::keygen::{range_keys::keygen::Greeted}::join_unsigned]: loop body 0:
    Source: 'range-keys/src/keygen.rs' -/
@[rust_loop_body]
def _root_.range_keys.keygen.Greeted.join_unsigned_loop.body
  (me : Std.Usize) (seed : Array Std.U8 64#usize)
  (lasting : Array Std.U8 32#usize) (sid : Array Std.U8 64#usize)
  (iter : core.ops.range.Range Std.Usize)
  (seeds : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 64#usize)))
  (reply : alloc.vec.Vec Std.U8) (digests : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec (Array Std.U8 64#usize))) × (alloc.vec.Vec Std.U8) ×
    (alloc.vec.Vec Std.U8)) ((zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8
    64#usize))) × (alloc.vec.Vec Std.U8) × (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (seeds, reply, digests))
  | some i =>
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
        64#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)))
        seeds
    let i1 ← lift (UScalar.cast .U8 me)
    let i2 ← lift (UScalar.cast .U8 i)
    let a ← label.kem_seed seed lasting sid i1 i2
    let v1 ← alloc.vec.Vec.push v a
    if i = me
    then
      let a1 := Array.repeat 64#usize 0#u8
      let s ← lift (Array.to_slice a1)
      let digests1 ←
        alloc.vec.Vec.extend_from_slice core.clone.CloneU8 digests s
      let seeds1 := deref_mut_back v1
      ok (cont (iter1, seeds1, reply, digests1))
    else
      let seeds1 := deref_mut_back v1
      let v2 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
          64#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)))
          seeds1
      let i3 ← i - 1#usize
      let a1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
          Std.U8 64#usize)) v2 i3
      let key ← ext.kem_key a1
      let s := alloc.vec.Vec.deref key
      let a2 ← label.key s
      let s1 ← lift (Array.to_slice a2)
      let digests1 ←
        alloc.vec.Vec.extend_from_slice core.clone.CloneU8 digests s1
      let s2 := alloc.vec.Vec.deref key
      let reply1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 reply s2
      ok (cont (iter1, seeds1, reply1, digests1))

/-- [range_keys::keygen::{range_keys::keygen::Greeted}::join_unsigned]: loop 0:
    Source: 'range-keys/src/keygen.rs' -/
@[rust_loop]
def _root_.range_keys.keygen.Greeted.join_unsigned_loop
  (iter : core.ops.range.Range Std.Usize) (me : Std.Usize)
  (seed : Array Std.U8 64#usize) (lasting : Array Std.U8 32#usize)
  (sid : Array Std.U8 64#usize)
  (seeds : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 64#usize)))
  (reply : alloc.vec.Vec Std.U8) (digests : alloc.vec.Vec Std.U8) :
  Result ((zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 64#usize))) ×
    (alloc.vec.Vec Std.U8) × (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, seeds1, reply1, digests1) =>
      keygen.Greeted.join_unsigned_loop.body me seed lasting sid iter1 seeds1
      reply1 digests1)
    (iter, seeds, reply, digests)

/-- [range_keys::keygen::{range_keys::keygen::Greeted}::join_unsigned]:
    Source: 'range-keys/src/keygen.rs' -/
def _root_.range_keys.keygen.Greeted.join_unsigned
  (self : keygen.Greeted) (group : shape.Group) («public» : Slice Std.U8)
  (shape1 : shape.Shape) (terms : nilas.certificate.Terms)
  (lives : Slice Std.U8) (seed : Array Std.U8 64#usize)
  (lasting : Array Std.U8 32#usize) :
  Result (core.result.Result (keygen.Joined × (alloc.vec.Vec Std.U8)) Abort)
  := do
  let a ← shape.Group.name group
  let b ←
    core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 self.group a
  if b
  then ok (core.result.Result.Err Abort.List)
  else
    let i ← lift (UScalar.cast .U8 self.me)
    let s ← nilas.list.List.key group.list i
    let b1 ← wire.equal s «public»
    if b1
    then
      let i1 := Slice.len lives
      let i2 ← 64#usize * group.n
      if i1 != i2
      then ok (core.result.Result.Err Abort.Malformed)
      else
        let b2 ← shape.Shape.fits shape1 group
        if b2
        then
          let b3 ← nilas.certificate.Terms.fit terms group.list
          if b3
          then
            let i3 ← self.me - 1#usize
            let i4 ← 64#usize * i3
            let i5 ← 64#usize * self.me
            let s1 ←
              core.slice.index.Slice.index
                (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) lives
                { start := i4, «end» := i5 }
            let s2 ← lift (Array.to_slice self.life)
            let b4 ← wire.equal s1 s2
            if b4
            then
              let v ← shape.Group.rule group
              let s3 := alloc.vec.Vec.deref v
              let a1 ← shape.Shape.encode shape1
              let s4 ← lift (Array.to_slice a1)
              let v1 ← nilas.certificate.Terms.encode terms
              let s5 := alloc.vec.Vec.deref v1
              let sid ← label.session self.group s3 s4 lives s5
              let v2 :=
                alloc.vec.Vec.with_capacity (Array Std.U8 64#usize) group.n
              let seeds ←
                zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
                  (Array.Insts.ZeroizeZeroize 64#usize (zeroize.Zeroize.Blanket
                  U8.Insts.ZeroizeDefaultIsZeroes))) v2
              let i6 ← group.n + 1#usize
              let (seeds1, reply, digests) ←
                keygen.Greeted.join_unsigned_loop
                  { start := 1#usize, «end» := i6 } self.me seed lasting sid
                  seeds (alloc.vec.Vec.new Std.U8) (alloc.vec.Vec.new Std.U8)
              let terms1 ←
                nilas.certificate.Terms.Insts.CoreCloneClone.clone terms
              let v3 ← alloc.slice.Slice.to_vec core.clone.CloneU8 lives
              ok (core.result.Result.Ok
                ({
                   group := self.group,
                   me := self.me,
                   shape := shape1,
                   terms := terms1,
                   sid,
                   lives := v3,
                   once := self.once,
                   seeds := seeds1,
                   keys := digests
                 }, reply))
            else ok (core.result.Result.Err Abort.Life)
          else ok (core.result.Result.Err Abort.Terms)
        else ok (core.result.Result.Err Abort.Malformed)
    else ok (core.result.Result.Err Abort.Identity)

/-- [range_keys::keygen::{range_keys::keygen::Greeted}::join]:
    Source: 'range-keys/src/keygen.rs' -/
def _root_.range_keys.keygen.Greeted.join
  (self : keygen.Greeted) (group : shape.Group) (identity : keygen.Identity)
  (shape1 : shape.Shape) (terms : nilas.certificate.Terms)
  (lives : Slice Std.U8) (seed : Array Std.U8 64#usize)
  (lasting : Array Std.U8 32#usize) (rnd : Array Std.U8 32#usize) :
  Result (core.result.Result (keygen.Joined × (alloc.vec.Vec Std.U8)) Abort)
  := do
  let s ← nilas.certificate.Identity.public_key identity
  let r ←
    keygen.Greeted.join_unsigned self group s shape1 terms lives seed lasting
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (joined, reply) := val
    let s1 ← lift (Array.to_slice keygen.JOIN)
    let a ← keygen.Joined.to_sign joined
    let s2 ← lift (Array.to_slice a)
    let r1 ← keygen.sign identity s1 s2 rnd
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let s3 := alloc.vec.Vec.deref val1
      let reply1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 reply s3
      ok (core.result.Result.Ok (joined, reply1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (keygen.Joined × (alloc.vec.Vec Std.U8)) (core.convert.FromSame Abort)
        residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (keygen.Joined × (alloc.vec.Vec Std.U8)) (core.convert.FromSame Abort)
      residual

/-- [range_keys::keygen::card_of_join_len]:
    Source: 'range-keys/src/keygen.rs' -/
def _root_.range_keys.keygen.card_of_join_len (group : shape.Group) : Result Std.Usize := do
  let i ← 64#usize * group.n
  let i1 ← i + shape.EK_LEN
  let i2 ← mldsa.params.Set.sig_len group.list.set
  i1 + i2

/-- [range_keys::keygen::joined]:
    Source: 'range-keys/src/keygen.rs' -/
def _root_.range_keys.keygen.joined
  (group : shape.Group) (sid : Array Std.U8 64#usize) (i : Std.Usize)
  (l : Std.Usize) (part : Slice Std.U8) :
  Result Bool
  := do
  let keys ← 64#usize * group.n
  let i1 ← lift (UScalar.cast .U8 l)
  let s ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.U8) part { «end» := keys }
  let signed ← label.join sid i1 s
  let i2 ← i - 1#usize
  let i3 ← 64#usize * i2
  let i4 ← 64#usize * i
  let s1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      Std.U8) part { start := i3, «end» := i4 }
  let i5 ← keys + shape.EK_LEN
  let s2 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      Std.U8) part { start := keys, «end» := i5 }
  let a ← label.key s2
  let s3 ← lift (Array.to_slice a)
  let b ← wire.equal s1 s3
  if b
  then
    let i6 ← lift (UScalar.cast .U8 l)
    let s4 ← nilas.list.List.key group.list i6
    let s5 ← lift (Array.to_slice keygen.JOIN)
    let s6 ← lift (Array.to_slice signed)
    let i7 ← keys + shape.EK_LEN
    let s7 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) part
        { start := i7 }
    nilas.ext.verify group.list.set s4 s5 s6 s7
  else ok false

/-- [range_keys::keygen::flagged]: loop body 0:
    Source: 'range-keys/src/keygen.rs' -/
@[rust_loop_body]
def _root_.range_keys.keygen.flagged_loop.body
  (request : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done good)
  | some l =>
    let i ← Slice.index_usize request l
    if i > 1#u8
    then ok (cont (iter1, false))
    else ok (cont (iter1, good))

/-- [range_keys::keygen::flagged]: loop 0:
    Source: 'range-keys/src/keygen.rs' -/
@[rust_loop]
def _root_.range_keys.keygen.flagged_loop
  (iter : core.ops.range.Range Std.Usize) (request : Slice Std.U8)
  (good : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, good1) => keygen.flagged_loop.body request iter1 good1)
    (iter, good)

/-- [range_keys::keygen::flagged]:
    Source: 'range-keys/src/keygen.rs' -/
def _root_.range_keys.keygen.flagged
  (group : shape.Group) (request : Slice Std.U8) : Result Bool := do
  let i := Slice.len request
  if i < group.n
  then ok false
  else keygen.flagged_loop { start := 0#usize, «end» := group.n } request true

/-- [range_keys::keygen::others]: loop body 0:
    Source: 'range-keys/src/keygen.rs' -/
@[rust_loop_body]
def _root_.range_keys.keygen.others_loop.body
  (me : Std.Usize) (flags : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize) (present : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done present)
  | some l =>
    if l != me
    then
      let i ← l - 1#usize
      let i1 ← Slice.index_usize flags i
      if i1 = 1#u8
      then
        let present1 ← alloc.vec.Vec.push present l
        ok (cont (iter1, present1))
      else ok (cont (iter1, present))
    else ok (cont (iter1, present))

/-- [range_keys::keygen::others]: loop 0:
    Source: 'range-keys/src/keygen.rs' -/
@[rust_loop]
def _root_.range_keys.keygen.others_loop
  (iter : core.ops.range.Range Std.Usize) (me : Std.Usize)
  (flags : Slice Std.U8) (present : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, present1) => keygen.others_loop.body me flags iter1 present1)
    (iter, present)

/-- [range_keys::keygen::others]:
    Source: 'range-keys/src/keygen.rs' -/
def _root_.range_keys.keygen.others
  (group : shape.Group) (me : Std.Usize) (flags : Slice Std.U8) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  let i ← group.n + 1#usize
  keygen.others_loop { start := 1#usize, «end» := i } me flags
    (alloc.vec.Vec.new Std.Usize)

/-- [range_keys::keygen::encapsulate_all]: loop body 0:
    Source: 'range-keys/src/keygen.rs' -/
@[rust_loop_body]
def _root_.range_keys.keygen.encapsulate_all_loop0.body
  (coins : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (z : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 32#usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8)) × (zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8
    32#usize)))) ((alloc.vec.Vec (alloc.vec.Vec Std.U8)) × (zeroize.Zeroizing
    (alloc.vec.Vec (Array Std.U8 32#usize)))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v, z))
  | some l =>
    let v1 ← alloc.vec.Vec.push v (alloc.vec.Vec.new Std.U8)
    let (v2, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
        32#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))) z
    let i ← 32#usize * l
    let a ← nilas.commit.salt_from coins i
    let v3 ← alloc.vec.Vec.push v2 a
    let z1 := deref_mut_back v3
    ok (cont (iter1, v1, z1))

/-- [range_keys::keygen::encapsulate_all]: loop 0:
    Source: 'range-keys/src/keygen.rs' -/
@[rust_loop]
def _root_.range_keys.keygen.encapsulate_all_loop0
  (iter : core.ops.range.Range Std.Usize) (coins : Slice Std.U8)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (z : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 32#usize))) :
  Result ((alloc.vec.Vec (alloc.vec.Vec Std.U8)) × (zeroize.Zeroizing
    (alloc.vec.Vec (Array Std.U8 32#usize))))
  := do
  loop
    (fun (iter1, v1, z1) => keygen.encapsulate_all_loop0.body coins iter1 v1
      z1)
    (iter, v, z)

/-- [range_keys::keygen::encapsulate_all]: loop body 1:
    Source: 'range-keys/src/keygen.rs' -/
@[rust_loop_body]
def _root_.range_keys.keygen.encapsulate_all_loop1.body
  (l : nilas.list.List) (r : nilas.params.Row) (b : nilas.list.Basis)
  (i : Std.Usize) (i1 : Std.Usize) (present : Slice Std.Usize)
  (parts : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array Std.U8 64#usize))
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (z : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 32#usize))) (good : Bool)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U8 64#usize)) × (alloc.vec.Vec (alloc.vec.Vec Std.U8)) ×
    (zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 32#usize))) × Bool)
    ((alloc.vec.Vec (Array Std.U8 64#usize)) × (alloc.vec.Vec (alloc.vec.Vec
    Std.U8)) × (zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 32#usize))) ×
    Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v, v1, z, good))
  | some j =>
    let i2 ←
      keygen.card_of_join_len
        { list := l, row := r, basis := b, n := i, f := i1 }
    let i3 ← i2 * j
    let i4 ← 64#usize * i
    let «at» ← i3 + i4
    let i5 ← «at» + shape.EK_LEN
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) parts { start := «at», «end» := i5 }
    let v2 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
        32#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))) z
    let i6 ← Slice.index_usize present j
    let i7 ← i6 - 1#usize
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
        32#usize)) v2 i7
    let o1 ← ext.encapsulate s a
    match o1 with
    | none => ok (cont (iter1, v, v1, z, false))
    | some p =>
      let (ciphertext, secret) := p
      let i8 ← «at» + shape.EK_LEN
      let s1 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) parts
          { start := «at», «end» := i8 }
      let a1 ← label.key s1
      let i9 ← Slice.index_usize present j
      let i10 ← i9 - 1#usize
      let (_, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
          Std.U8 64#usize)) v i10
      let i11 ← Slice.index_usize present j
      let i12 ← i11 - 1#usize
      let (_, index_mut_back1) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec Std.U8)) v1 i12
      let (v3, deref_mut_back) ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
          (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
          32#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)))
          z
      let i13 ← Slice.index_usize present j
      let i14 ← i13 - 1#usize
      let (_, index_mut_back2) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
          Std.U8 32#usize)) v3 i14
      let v4 := index_mut_back2 secret
      let z1 := deref_mut_back v4
      let v5 := index_mut_back1 ciphertext
      let v6 := index_mut_back a1
      ok (cont (iter1, v6, v5, z1, good))

/-- [range_keys::keygen::encapsulate_all]: loop 1:
    Source: 'range-keys/src/keygen.rs' -/
@[rust_loop]
def _root_.range_keys.keygen.encapsulate_all_loop1
  (iter : core.ops.range.Range Std.Usize) (l : nilas.list.List)
  (r : nilas.params.Row) (b : nilas.list.Basis) (i : Std.Usize)
  (i1 : Std.Usize) (present : Slice Std.Usize) (parts : Slice Std.U8)
  (v : alloc.vec.Vec (Array Std.U8 64#usize))
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (z : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 32#usize))) (good : Bool)
  :
  Result ((alloc.vec.Vec (Array Std.U8 64#usize)) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8)) × (zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8
    32#usize))) × Bool)
  := do
  loop
    (fun (iter1, v2, v3, z1, good1) => keygen.encapsulate_all_loop1.body l r b
      i i1 present parts iter1 v2 v3 z1 good1)
    (iter, v, v1, z, good)

/-- [range_keys::keygen::encapsulate_all]:
    Source: 'range-keys/src/keygen.rs' -/
def _root_.range_keys.keygen.encapsulate_all
  (group : shape.Group) (present : Slice Std.Usize) (parts : Slice Std.U8)
  (coins : Slice Std.U8) :
  Result (core.result.Result keygen.Keys Abort)
  := do
  let a := Array.repeat 64#usize 0#u8
  let v ←
    alloc.vec.from_elem (core.clone.CloneArray 64#usize core.clone.CloneU8) a
      group.n
  let v1 := alloc.vec.Vec.with_capacity (Array Std.U8 32#usize) group.n
  let z ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes))) v1
  let (v2, z1) ←
    keygen.encapsulate_all_loop0 { start := 0#usize, «end» := group.n } coins
      (alloc.vec.Vec.new (alloc.vec.Vec Std.U8)) z
  let i := Slice.len present
  let (v3, v4, z2, good) ←
    keygen.encapsulate_all_loop1 { start := 0#usize, «end» := i } group.list
      group.row group.basis group.n group.f present parts v v2 z1 true
  if good
  then
    ok (core.result.Result.Ok
      { digests := v3, ciphertexts := v4, secrets := z2 })
  else ok (core.result.Result.Err Abort.Join)

/-- [range_keys::keygen::base_rows]: loop body 0:
    Source: 'range-keys/src/keygen.rs' -/
@[rust_loop_body]
def _root_.range_keys.keygen.base_rows_loop.body
  (sid : Array Std.U8 64#usize) (me : Std.Usize) (keys : keygen.Keys)
  (count : Std.Usize) (points : alloc.vec.Vec Std.U32)
  (iter : core.ops.range.Range Std.Usize)
  (rows : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec Std.U32))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec (alloc.vec.Vec Std.U32)))) (zeroize.Zeroizing (alloc.vec.Vec
    (alloc.vec.Vec Std.U32))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done rows)
  | some j =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
        points j
    let l ← lift (UScalar.cast .Usize i)
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes))) rows
    let i1 ← lift (UScalar.cast .U8 me)
    let i2 ← lift (UScalar.cast .U8 l)
    let v1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
        32#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)))
        keys.secrets
    let i3 ← l - 1#usize
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
        32#usize)) v1 i3
    let v2 ← label.stream sid i1 i2 a count
    let v3 ← alloc.vec.Vec.push v v2
    let rows1 := deref_mut_back v3
    ok (cont (iter1, rows1))

/-- [range_keys::keygen::base_rows]: loop 0:
    Source: 'range-keys/src/keygen.rs' -/
@[rust_loop]
def _root_.range_keys.keygen.base_rows_loop
  (iter : core.ops.range.Range Std.Usize) (sid : Array Std.U8 64#usize)
  (me : Std.Usize) (keys : keygen.Keys) (count : Std.Usize)
  (points : alloc.vec.Vec Std.U32)
  (rows : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec Std.U32))) :
  Result (zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec Std.U32)))
  := do
  loop
    (fun (iter1, rows1) => keygen.base_rows_loop.body sid me keys count points
      iter1 rows1)
    (iter, rows)

/-- [range_keys::keygen::base_rows]:
    Source: 'range-keys/src/keygen.rs' -/
def _root_.range_keys.keygen.base_rows
  (group : shape.Group) (sid : Array Std.U8 64#usize) (me : Std.Usize)
  (values : alloc.vec.Vec Std.U32) (keys : keygen.Keys) :
  Result (zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec Std.U32)))
  := do
  let count := alloc.vec.Vec.len values
  let points ← shape.Group.base group me
  let rows ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes))) (alloc.vec.Vec.new (alloc.vec.Vec
      Std.U32))
  let (v, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes))) rows
  let v1 ← alloc.vec.Vec.push v values
  let i := alloc.vec.Vec.len points
  let rows1 := deref_mut_back v1
  keygen.base_rows_loop { start := 1#usize, «end» := i } sid me keys count
    points rows1

/-- [range_keys::keygen::parcels]: loop body 0:
    Source: 'range-keys/src/keygen.rs' -/
@[rust_loop_body]
def _root_.range_keys.keygen.parcels_loop.body
  (l : nilas.list.List) (r : nilas.params.Row) (b : nilas.list.Basis)
  (i : Std.Usize) (i1 : Std.Usize) (sid : Array Std.U8 64#usize)
  (me : Std.Usize) (base : Slice (alloc.vec.Vec Std.U32)) (keys : keygen.Keys)
  (iter : core.ops.range.Range Std.Usize) (front : alloc.vec.Vec Std.U8)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8) × (alloc.vec.Vec Std.U8)) ((alloc.vec.Vec Std.U8) × (alloc.vec.Vec
    Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, front))
  | some l1 =>
    let i2 ← l1 - 1#usize
    let v ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U8)) keys.ciphertexts i2
    let b1 ← alloc.vec.Vec.is_empty Global v
    if b1
    then
      let a := Array.repeat 64#usize 0#u8
      let s ← lift (Array.to_slice a)
      let front1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 front s
      ok (cont (iter1, front1, out))
    else
      let i3 ← l1 - 1#usize
      let v1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec Std.U8)) keys.ciphertexts i3
      let s := alloc.vec.Vec.deref v1
      let v2 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
          32#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)))
          keys.secrets
      let i4 ← l1 - 1#usize
      let a ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
          Std.U8 32#usize)) v2 i4
      let parcel ←
        deal.parcel { list := l, row := r, basis := b, n := i, f := i1 } sid me
          base l1 s a
      let i5 ← l1 - 1#usize
      let a1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
          Std.U8 64#usize)) keys.digests i5
      let s1 ← lift (Array.to_slice a1)
      let s2 := alloc.vec.Vec.deref parcel
      let a2 ← label.leaf s1 s2
      let s3 ← lift (Array.to_slice a2)
      let front1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 front s3
      let s4 := alloc.vec.Vec.deref parcel
      let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s4
      ok (cont (iter1, front1, out1))

/-- [range_keys::keygen::parcels]: loop 0:
    Source: 'range-keys/src/keygen.rs' -/
@[rust_loop]
def _root_.range_keys.keygen.parcels_loop
  (iter : core.ops.range.Range Std.Usize) (l : nilas.list.List)
  (r : nilas.params.Row) (b : nilas.list.Basis) (i : Std.Usize)
  (i1 : Std.Usize) (sid : Array Std.U8 64#usize) (me : Std.Usize)
  (base : Slice (alloc.vec.Vec Std.U32)) (keys : keygen.Keys)
  (front : alloc.vec.Vec Std.U8) (out : alloc.vec.Vec Std.U8) :
  Result ((alloc.vec.Vec Std.U8) × (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, front1, out1) => keygen.parcels_loop.body l r b i i1 sid me
      base keys iter1 front1 out1)
    (iter, front, out)

/-- [range_keys::keygen::parcels]:
    Source: 'range-keys/src/keygen.rs' -/
def _root_.range_keys.keygen.parcels
  (group : shape.Group) (sid : Array Std.U8 64#usize) (me : Std.Usize)
  (base : Slice (alloc.vec.Vec Std.U32)) (keys : keygen.Keys)
  (front : alloc.vec.Vec Std.U8) :
  Result ((alloc.vec.Vec Std.U8) × (alloc.vec.Vec Std.U8))
  := do
  let i ← group.n + 1#usize
  keygen.parcels_loop { start := 1#usize, «end» := i } group.list group.row
    group.basis group.n group.f sid me base keys front (alloc.vec.Vec.new
    Std.U8)

/-- [range_keys::keygen::outgoing]: loop body 0:
    Source: 'range-keys/src/keygen.rs' -/
@[rust_loop_body]
def _root_.range_keys.keygen.outgoing_loop.body
  (sid : Array Std.U8 64#usize) (me : Std.Usize) (keys : keygen.Keys)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array Std.U8 32#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U8 32#usize))) (alloc.vec.Vec (Array Std.U8 32#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some l =>
    let i ← lift (UScalar.cast .U8 me)
    let i1 ← lift (UScalar.cast .U8 l)
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
        32#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)))
        keys.secrets
    let i2 ← l - 1#usize
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
        32#usize)) v i2
    let a1 ← label.tag_key sid i i1 a
    let out1 ← alloc.vec.Vec.push out a1
    ok (cont (iter1, out1))

/-- [range_keys::keygen::outgoing]: loop 0:
    Source: 'range-keys/src/keygen.rs' -/
@[rust_loop]
def _root_.range_keys.keygen.outgoing_loop
  (iter : core.ops.range.Range Std.Usize) (sid : Array Std.U8 64#usize)
  (me : Std.Usize) (keys : keygen.Keys)
  (out : alloc.vec.Vec (Array Std.U8 32#usize)) :
  Result (alloc.vec.Vec (Array Std.U8 32#usize))
  := do
  loop
    (fun (iter1, out1) => keygen.outgoing_loop.body sid me keys iter1 out1)
    (iter, out)

/-- [range_keys::keygen::outgoing]:
    Source: 'range-keys/src/keygen.rs' -/
def _root_.range_keys.keygen.outgoing
  (group : shape.Group) (sid : Array Std.U8 64#usize) (me : Std.Usize)
  (keys : keygen.Keys) :
  Result echo.Links
  := do
  let out := alloc.vec.Vec.with_capacity (Array Std.U8 32#usize) group.n
  let i ← group.n + 1#usize
  let out1 ←
    keygen.outgoing_loop { start := 1#usize, «end» := i } sid me keys out
  let back ←
    alloc.vec.CloneVec.clone (core.clone.CloneArray 32#usize
      core.clone.CloneU8) out1
  let v ← alloc.vec.from_elem core.clone.CloneBool false group.n
  ok { me, out := out1, back, heard := v }

/-- [range_keys::keygen::backed_lives]: loop body 0:
    Source: 'range-keys/src/keygen.rs' -/
@[rust_loop_body]
def _root_.range_keys.keygen.backed_lives_loop.body
  (present : Slice Std.Usize) (lives : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array Std.U8 64#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U8 64#usize))) (alloc.vec.Vec (Array Std.U8 64#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let i ← Slice.index_usize present j
    let i1 ← i - 1#usize
    let i2 ← 64#usize * i1
    let a ← nilas.commit.digest_from lives i2
    let i3 ← Slice.index_usize present j
    let i4 ← i3 - 1#usize
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U8 64#usize)) out i4
    let out1 := index_mut_back a
    ok (cont (iter1, out1))

/-- [range_keys::keygen::backed_lives]: loop 0:
    Source: 'range-keys/src/keygen.rs' -/
@[rust_loop]
def _root_.range_keys.keygen.backed_lives_loop
  (iter : core.ops.range.Range Std.Usize) (present : Slice Std.Usize)
  (lives : Slice Std.U8) (out : alloc.vec.Vec (Array Std.U8 64#usize)) :
  Result (alloc.vec.Vec (Array Std.U8 64#usize))
  := do
  loop
    (fun (iter1, out1) => keygen.backed_lives_loop.body present lives iter1
      out1)
    (iter, out)

/-- [range_keys::keygen::backed_lives]:
    Source: 'range-keys/src/keygen.rs' -/
def _root_.range_keys.keygen.backed_lives
  (group : shape.Group) (present : Slice Std.Usize) (lives : Slice Std.U8) :
  Result (alloc.vec.Vec (Array Std.U8 64#usize))
  := do
  let a := Array.repeat 64#usize 0#u8
  let out ←
    alloc.vec.from_elem (core.clone.CloneArray 64#usize core.clone.CloneU8) a
      group.n
  let i := Slice.len present
  keygen.backed_lives_loop { start := 0#usize, «end» := i } present lives out

/-- [range_keys::keygen::{range_keys::keygen::Joined}::admit]: loop body 0:
    Source: 'range-keys/src/keygen.rs' -/
@[rust_loop_body]
def _root_.range_keys.keygen.Joined.admit_loop.body
  (i : Std.Usize) (a : Array Std.U8 64#usize) (l : nilas.list.List)
  (r : nilas.params.Row) (b : nilas.list.Basis) (i1 : Std.Usize)
  (i2 : Std.Usize) (request : Slice Std.U8) (present : alloc.vec.Vec Std.Usize)
  (len : Std.Usize) (iter : core.ops.range.Range Std.Usize) (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done good)
  | some j =>
    let i3 ← len * j
    let i4 ← i1 + i3
    let i5 ← j + 1#usize
    let i6 ← len * i5
    let i7 ← i1 + i6
    let part ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) request { start := i4, «end» := i7 }
    let i8 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        present j
    let b1 ←
      keygen.joined { list := l, row := r, basis := b, n := i1, f := i2 } a i
        i8 part
    if b1
    then ok (cont (iter1, good))
    else ok (cont (iter1, false))

/-- [range_keys::keygen::{range_keys::keygen::Joined}::admit]: loop 0:
    Source: 'range-keys/src/keygen.rs' -/
@[rust_loop]
def _root_.range_keys.keygen.Joined.admit_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (a : Array Std.U8 64#usize) (l : nilas.list.List) (r : nilas.params.Row)
  (b : nilas.list.Basis) (i1 : Std.Usize) (i2 : Std.Usize)
  (request : Slice Std.U8) (present : alloc.vec.Vec Std.Usize)
  (len : Std.Usize) (good : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, good1) => keygen.Joined.admit_loop.body i a l r b i1 i2
      request present len iter1 good1)
    (iter, good)

/-- [range_keys::keygen::{range_keys::keygen::Joined}::admit]:
    Source: 'range-keys/src/keygen.rs' -/
def _root_.range_keys.keygen.Joined.admit
  (self : keygen.Joined) (group : shape.Group) (request : Slice Std.U8) :
  Result (core.result.Result (alloc.vec.Vec Std.Usize) Abort)
  := do
  let a ← shape.Group.name group
  let b ←
    core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 self.group a
  if b
  then ok (core.result.Result.Err Abort.List)
  else
    let b1 ← keygen.flagged group request
    if b1
    then
      let present ← keygen.others group self.me request
      let i := alloc.vec.Vec.len present
      let i1 ← i + 1#usize
      let i2 ← shape.Group.quorum group
      if i1 < i2
      then ok (core.result.Result.Err Abort.Life)
      else
        let len ← keygen.card_of_join_len group
        let i3 := Slice.len request
        let i4 := alloc.vec.Vec.len present
        let i5 ← len * i4
        let i6 ← group.n + i5
        if i3 != i6
        then ok (core.result.Result.Err Abort.Malformed)
        else
          let i7 := alloc.vec.Vec.len present
          let good ←
            keygen.Joined.admit_loop { start := 0#usize, «end» := i7 } 
              self.me self.sid group.list group.row group.basis group.n 
              group.f request present len true
          if good
          then ok (core.result.Result.Ok present)
          else ok (core.result.Result.Err Abort.Join)
    else ok (core.result.Result.Err Abort.Malformed)

/-- [range_keys::keygen::{range_keys::keygen::Joined}::deal]:
    Source: 'range-keys/src/keygen.rs' -/
def _root_.range_keys.keygen.Joined.deal
  (self : keygen.Joined) (group : shape.Group) (request : Slice Std.U8)
  (seed : Array Std.U8 64#usize) (lasting : Array Std.U8 32#usize)
  (rnd : Array Std.U8 32#usize) :
  Result (core.result.Result (keygen.Dealt × (alloc.vec.Vec Std.U8)) Abort)
  := do
  let r ← keygen.Joined.admit self group request
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i ← shape.Shape.lots self.shape group
    let i1 ← shape.SEED * i
    let count ← i1 + shape.DEGREE_TESTS
    let i2 ← lift (UScalar.cast .U8 self.me)
    let (coins, fresh) ←
      label.dealer seed lasting self.sid i2 request group.n count
    let s := alloc.vec.Vec.deref val
    let s1 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) request
        { start := group.n }
    let s2 := alloc.vec.Vec.deref coins
    let keys ← keygen.encapsulate_all group s s1 s2
    let _ ←
      alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes) coins
    let b ← core.result.Result.is_err keys
    let fresh1 ←
      if b
      then
        alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
          U32.Insts.ZeroizeDefaultIsZeroes) fresh
      else ok fresh
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch keys
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let i3 ← lift (UScalar.cast .U8 self.me)
      let s3 := alloc.vec.Vec.deref fresh1
      let lots ← deal.form_lots group self.shape self.sid i3 s3
      let _ ←
        alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
          U32.Insts.ZeroizeDefaultIsZeroes) fresh1
      let s4 := alloc.vec.Vec.deref lots.digests
      ct.open_slice core.marker.CopyU8 s4
      let s5 := alloc.vec.Vec.deref lots.bodies
      ct.open_slice core.marker.CopyU8 s5
      let base ← keygen.base_rows group self.sid self.me lots.values val1
      let s6 := alloc.vec.Vec.deref lots.digests
      let a ← label.digests s6
      let s7 ← lift (Array.to_slice a)
      let header ← alloc.slice.Slice.to_vec core.clone.CloneU8 s7
      let s8 := alloc.vec.Vec.deref lots.bodies
      let a1 ← label.bodies s8
      let s9 ← lift (Array.to_slice a1)
      let header1 ←
        alloc.vec.Vec.extend_from_slice core.clone.CloneU8 header s9
      let v ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U32.Insts.ZeroizeDefaultIsZeroes))) base
      let s10 := alloc.vec.Vec.deref v
      let (parcels, header2) ←
        keygen.parcels group self.sid self.me s10 val1 header1
      let i4 ← lift (UScalar.cast .U8 self.me)
      let v1 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U32.Insts.ZeroizeDefaultIsZeroes))) base
      let s11 := alloc.vec.Vec.deref v1
      let header3 ← deal.close_header group self.shape self.sid i4 s11 header2
      let i5 ← lift (UScalar.cast .U8 self.me)
      let s12 := alloc.vec.Vec.deref header3
      let digest ← label.header self.sid i5 s12
      let v2 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes)) self.once
      let s13 := alloc.vec.Vec.deref v2
      let r1 ← keygen.one_time s13
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        let s14 ← nilas.certificate.Identity.public_key val2
        let header4 ←
          alloc.vec.Vec.extend_from_slice core.clone.CloneU8 header3 s14
        let s15 ← lift (Array.to_slice deal.DEAL)
        let s16 ← lift (Array.to_slice digest)
        let r2 ← keygen.sign val2 s15 s16 rnd
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r2
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue val3 =>
          let s17 := alloc.vec.Vec.deref val3
          let header5 ←
            alloc.vec.Vec.extend_from_slice core.clone.CloneU8 header4 s17
          let s18 := alloc.vec.Vec.deref lots.digests
          let header6 ←
            alloc.vec.Vec.extend_from_slice core.clone.CloneU8 header5 s18
          let s19 := alloc.vec.Vec.deref lots.bodies
          let header7 ←
            alloc.vec.Vec.extend_from_slice core.clone.CloneU8 header6 s19
          let s20 := alloc.vec.Vec.deref parcels
          let header8 ←
            alloc.vec.Vec.extend_from_slice core.clone.CloneU8 header7 s20
          let v3 ←
            alloc.vec.from_elem (core.clone.CloneallocvecVec
              core.clone.CloneU32) (alloc.vec.Vec.new Std.U32) group.n
          let z ←
            zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
              (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
              U32.Insts.ZeroizeDefaultIsZeroes))) v3
          let v4 ←
            alloc.vec.from_elem (core.clone.CloneallocvecVec
              core.clone.CloneU8) (alloc.vec.Vec.new Std.U8) group.n
          let a2 := Array.repeat 64#usize 0#u8
          let v5 ←
            alloc.vec.from_elem (core.clone.CloneArray 64#usize
              core.clone.CloneU8) a2 group.n
          let v6 ←
            zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
              (alloc.vec.Vec.Insts.ZeroizeZeroize
              (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
              U32.Insts.ZeroizeDefaultIsZeroes))) base
          let s21 := alloc.vec.Vec.deref v6
          let v7 ← deal.points_at group self.me s21 self.me
          let (v8, deref_mut_back) ←
            zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
              (alloc.vec.Vec.Insts.ZeroizeZeroize
              (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
              U32.Insts.ZeroizeDefaultIsZeroes))) z
          let i6 ← self.me - 1#usize
          let (_, index_mut_back) ←
            alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
              (alloc.vec.Vec Std.U32)) v8 i6
          let i7 ← self.me - 1#usize
          let (_, index_mut_back1) ←
            alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
              (alloc.vec.Vec Std.U8)) v4 i7
          let i8 ← self.me - 1#usize
          let (_, index_mut_back2) ←
            alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
              (Array Std.U8 64#usize)) v5 i8
          let l ← keygen.outgoing group self.sid self.me val1
          let s22 := alloc.vec.Vec.deref val
          let s23 := alloc.vec.Vec.deref self.lives
          let once ← keygen.backed_lives group s22 s23
          let v9 := index_mut_back v7
          let z1 := deref_mut_back v9
          let v10 := index_mut_back1 lots.digests
          let v11 := index_mut_back2 digest
          ok (core.result.Result.Ok
            ({
               session :=
                 {
                   group := self.group,
                   shape := self.shape,
                   terms := self.terms,
                   sid := self.sid,
                   links := l
                 },
               seeds := self.seeds,
               keys := self.keys,
               once,
               held := { points := z1, digests := v10, headers := v11 }
             }, header8))
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (keygen.Dealt × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
            Abort) residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (keygen.Dealt × (alloc.vec.Vec Std.U8)) (core.convert.FromSame Abort)
          residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (keygen.Dealt × (alloc.vec.Vec Std.U8)) (core.convert.FromSame Abort)
        residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (keygen.Dealt × (alloc.vec.Vec Std.U8)) (core.convert.FromSame Abort)
      residual

/-- [range_keys::keygen::shown_len]:
    Source: 'range-keys/src/keygen.rs' -/
def _root_.range_keys.keygen.shown_len
  (group : shape.Group) (shape1 : shape.Shape) (i : Std.Usize) (l : Std.Usize)
  :
  Result Std.Usize
  := do
  let i1 ← shape.Group.header_len group
  let i2 ← shape.SEAL_LEN
  let i3 ← i1 + i2
  let i4 ← shape.Shape.lots shape1 group
  let i5 ← 64#usize * i4
  let i6 ← i3 + i5
  let i7 ← deal.parcel_len group shape1 i l
  i6 + i7

/-- [range_keys::keygen::{range_keys::keygen::Dealt}::take]:
    Source: 'range-keys/src/keygen.rs' -/
def _root_.range_keys.keygen.Dealt.take
  (self : keygen.Dealt) (group : shape.Group) (i : Std.Usize)
  (shown : Slice Std.U8) :
  Result (Std.U8 × keygen.Dealt)
  := do
  let a ← shape.Group.header_len group
  let i1 ← shape.SEAL_LEN
  let b ← a + i1
  let i2 ← shape.Shape.lots self.session.shape group
  let i3 ← 64#usize * i2
  let c ← b + i3
  let i4 ← i - 1#usize
  let a1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
      64#usize)) self.once i4
  let s ← lift (Array.to_slice a1)
  let i5 ← i - 1#usize
  let i6 ← 64#usize * i5
  let i7 ← 64#usize * i
  let s1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
      self.keys { start := i6, «end» := i7 }
  let s2 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.U8) shown { «end» := a }
  let s3 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      Std.U8) shown { start := a, «end» := b }
  let s4 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      Std.U8) shown { start := b, «end» := c }
  let s5 ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) shown
      { start := c }
  let b1 ←
    deal.authentic self.session.sid i self.session.links.me s s1 s2 s3 s4 s5
  if b1
  then
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
        64#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)))
        self.seeds
    let i8 ← i - 1#usize
    let a2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
        64#usize)) v i8
    let s6 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) shown
        { start := c }
    let secret ← deal.secret_of a2 s6
    let s7 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) shown
        { «end» := a }
    let s8 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) shown
        { start := c }
    let points ←
      deal.receive group self.session.shape self.session.sid i
        self.session.links.me s7 s8 secret
    let i9 ← lift (UScalar.cast .U8 i)
    let i10 ← lift (UScalar.cast .U8 self.session.links.me)
    let key ← label.tag_key self.session.sid i9 i10 secret
    let _ ←
      Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes) secret
    match points with
    | core.result.Result.Ok points1 =>
      let i11 ← i - 1#usize
      let (_, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
          Std.U8 32#usize)) self.session.links.back i11
      let i12 ← i - 1#usize
      let (_, index_mut_back1) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Bool)
          self.session.links.heard i12
      let (v1, deref_mut_back) ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
          (alloc.vec.Vec.Insts.ZeroizeZeroize
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U32.Insts.ZeroizeDefaultIsZeroes))) self.held.points
      let i13 ← i - 1#usize
      let (_, index_mut_back2) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec Std.U32)) v1 i13
      let s9 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) shown
          { start := b, «end» := c }
      let v2 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s9
      let i14 ← i - 1#usize
      let (_, index_mut_back3) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec Std.U8)) self.held.digests i14
      let i15 ← lift (UScalar.cast .U8 i)
      let s10 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) shown
          { «end» := a }
      let a3 ← label.header self.session.sid i15 s10
      let i16 ← i - 1#usize
      let (_, index_mut_back4) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
          Std.U8 64#usize)) self.held.headers i16
      let v3 := index_mut_back key
      let v4 := index_mut_back1 true
      let v5 := index_mut_back2 points1
      let z := deref_mut_back v5
      let v6 := index_mut_back3 v2
      let v7 := index_mut_back4 a3
      ok (keygen.GOOD,
        {
          self
            with
            session :=
              {
                self.session
                  with
                  links := { self.session.links with back := v3, heard := v4 }
              },
            held := { points := z, digests := v6, headers := v7 }
        })
    | core.result.Result.Err _ => ok (keygen.COMPLAINT, self)
  else ok (keygen.MISSING, self)

/-- [range_keys::keygen::{range_keys::keygen::Dealt}::places]: loop body 0:
    Source: 'range-keys/src/keygen.rs' -/
@[rust_loop_body]
def _root_.range_keys.keygen.Dealt.places_loop.body
  (self : keygen.Dealt) (s : shape.Shape) (l : nilas.list.List)
  (r : nilas.params.Row) (b : nilas.list.Basis) («at» : Std.Usize)
  (i : Std.Usize) (request : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize) (places : alloc.vec.Vec Std.Usize)
  (at1 : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize) × Std.Usize) ((alloc.vec.Vec Std.Usize) × Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (places, at1))
  | some i1 =>
    if i1 != self.session.links.me
    then
      let i2 ← i1 - 1#usize
      let i3 ← Slice.index_usize request i2
      if i3 = 1#u8
      then
        let places1 ← alloc.vec.Vec.push places at1
        let i4 ←
          keygen.shown_len
            { list := l, row := r, basis := b, n := «at», f := i } s i1
            self.session.links.me
        let at2 ← at1 + i4
        ok (cont (iter1, places1, at2))
      else
        let places1 ← alloc.vec.Vec.push places 0#usize
        ok (cont (iter1, places1, at1))
    else
      let places1 ← alloc.vec.Vec.push places 0#usize
      ok (cont (iter1, places1, at1))

/-- [range_keys::keygen::{range_keys::keygen::Dealt}::places]: loop 0:
    Source: 'range-keys/src/keygen.rs' -/
@[rust_loop]
def _root_.range_keys.keygen.Dealt.places_loop
  (self : keygen.Dealt) (iter : core.ops.range.Range Std.Usize)
  (s : shape.Shape) (l : nilas.list.List) (r : nilas.params.Row)
  (b : nilas.list.Basis) («at» : Std.Usize) (i : Std.Usize)
  (request : Slice Std.U8) (places : alloc.vec.Vec Std.Usize) (at1 : Std.Usize)
  :
  Result ((alloc.vec.Vec Std.Usize) × Std.Usize)
  := do
  loop
    (fun (iter1, places1, at2) => keygen.Dealt.places_loop.body self s l r b
      «at» i request iter1 places1 at2)
    (iter, places, at1)

/-- [range_keys::keygen::{range_keys::keygen::Dealt}::places]:
    Source: 'range-keys/src/keygen.rs' -/
def _root_.range_keys.keygen.Dealt.places
  (self : keygen.Dealt) (group : shape.Group) (request : Slice Std.U8) :
  Result (core.result.Result (alloc.vec.Vec Std.Usize) Abort)
  := do
  let b ← keygen.flagged group request
  if b
  then
    let i ← group.n + 1#usize
    let (places, «at») ←
      keygen.Dealt.places_loop self { start := 1#usize, «end» := i }
        self.session.shape group.list group.row group.basis group.n group.f
        request (alloc.vec.Vec.new Std.Usize) group.n
    let i1 := Slice.len request
    if «at» = i1
    then ok (core.result.Result.Ok places)
    else ok (core.result.Result.Err Abort.Malformed)
  else ok (core.result.Result.Err Abort.Malformed)

/-- [range_keys::keygen::{range_keys::keygen::Dealt}::check]: loop body 0:
    Source: 'range-keys/src/keygen.rs' -/
@[rust_loop_body]
def _root_.range_keys.keygen.Dealt.check_loop.body
  (l : nilas.list.List) (r : nilas.params.Row) (b : nilas.list.Basis)
  (i : Std.Usize) (i1 : Std.Usize) (request : Slice Std.U8)
  (places : alloc.vec.Vec Std.Usize) (me : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (self : keygen.Dealt)
  (reply : alloc.vec.Vec Std.U8) (shown_seeds : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × keygen.Dealt ×
    (alloc.vec.Vec Std.U8) × (alloc.vec.Vec Std.U8)) (keygen.Dealt ×
    (alloc.vec.Vec Std.U8) × (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, reply, shown_seeds))
  | some i2 =>
    let i3 ← i2 - 1#usize
    let «at» ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        places i3
    let verdict ← if i2 = me
                  then ok keygen.GOOD
                  else ok keygen.MISSING
    let (self1, verdict1) ←
      if «at» > 0#usize
      then
        do
        let len ←
          keygen.shown_len { list := l, row := r, basis := b, n := i, f := i1 }
            self.session.shape i2 me
        let i4 ← «at» + len
        let s ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) request
            { start := «at», «end» := i4 }
        let (verdict2, self2) ←
          keygen.Dealt.take self
            { list := l, row := r, basis := b, n := i, f := i1 } i2 s
        ok (self2, verdict2)
      else ok (self, verdict)
    let (self2, shown_seeds1) ←
      if verdict1 = keygen.COMPLAINT
      then
        do
        let v ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
            (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
            64#usize (zeroize.Zeroize.Blanket
            U8.Insts.ZeroizeDefaultIsZeroes))) self1.seeds
        let i4 ← i2 - 1#usize
        let a ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
            Std.U8 64#usize)) v i4
        let s ← lift (Array.to_slice a)
        let shown_seeds2 ←
          alloc.vec.Vec.extend_from_slice core.clone.CloneU8 shown_seeds s
        ok (self1, shown_seeds2)
      else ok (self1, shown_seeds)
    let reply1 ← alloc.vec.Vec.push reply verdict1
    ok (cont (iter1, self2, reply1, shown_seeds1))

/-- [range_keys::keygen::{range_keys::keygen::Dealt}::check]: loop 0:
    Source: 'range-keys/src/keygen.rs' -/
@[rust_loop]
def _root_.range_keys.keygen.Dealt.check_loop
  (iter : core.ops.range.Range Std.Usize) (self : keygen.Dealt)
  (l : nilas.list.List) (r : nilas.params.Row) (b : nilas.list.Basis)
  (i : Std.Usize) (i1 : Std.Usize) (request : Slice Std.U8)
  (places : alloc.vec.Vec Std.Usize) (me : Std.Usize)
  (reply : alloc.vec.Vec Std.U8) (shown_seeds : alloc.vec.Vec Std.U8) :
  Result (keygen.Dealt × (alloc.vec.Vec Std.U8) × (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, self1, reply1, shown_seeds1) => keygen.Dealt.check_loop.body l
      r b i i1 request places me iter1 self1 reply1 shown_seeds1)
    (iter, self, reply, shown_seeds)

/-- [range_keys::keygen::{range_keys::keygen::Dealt}::check]:
    Source: 'range-keys/src/keygen.rs' -/
def _root_.range_keys.keygen.Dealt.check
  (self : keygen.Dealt) (group : shape.Group) (request : Slice Std.U8) :
  Result (core.result.Result (keygen.Checked × (alloc.vec.Vec Std.U8)) Abort)
  := do
  let r ← echo.Session.on self.session group
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let r1 ← keygen.Dealt.places self group request
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let i ← 64#usize * group.n
      let shown_seeds := alloc.vec.Vec.with_capacity Std.U8 i
      let i1 ← group.n + 1#usize
      let (self1, reply, shown_seeds1) ←
        keygen.Dealt.check_loop { start := 1#usize, «end» := i1 } self
          group.list group.row group.basis group.n group.f request val
          self.session.links.me (alloc.vec.Vec.new Std.U8) shown_seeds
      let s := alloc.vec.Vec.deref shown_seeds1
      let reply1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 reply s
      let _ ←
        alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes) shown_seeds1
      ok (core.result.Result.Ok
        ({ session := self1.session, held := self1.held }, reply1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (keygen.Checked × (alloc.vec.Vec Std.U8)) (core.convert.FromSame Abort)
        residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (keygen.Checked × (alloc.vec.Vec Std.U8)) (core.convert.FromSame Abort)
      residual

/-- [range_keys::keygen::{range_keys::keygen::Checked}::echo]: loop body 0:
    Source: 'range-keys/src/keygen.rs' -/
@[rust_loop_body]
def _root_.range_keys.keygen.Checked.echo_loop.body
  (h : keygen.Holdings) (counted : alloc.vec.Vec Std.U8)
  (iter : core.ops.range.Range Std.Usize) (headers : alloc.vec.Vec Std.U8)
  (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8) × Bool) (keygen.Holdings × (alloc.vec.Vec Std.U8) × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (h, headers, good))
  | some j =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8)
        counted j
    let i1 ← lift (UScalar.cast .Usize i)
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes))) 
        h.points
    let i2 ← i1 - 1#usize
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U32)) v i2
    let b ← alloc.vec.Vec.is_empty Global v1
    let good1 ← if b
                then ok false
                else ok good
    let i3 ← i1 - 1#usize
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
        64#usize)) h.headers i3
    let s ← lift (Array.to_slice a)
    let headers1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 headers s
    ok (cont (iter1, headers1, good1))

/-- [range_keys::keygen::{range_keys::keygen::Checked}::echo]: loop 0:
    Source: 'range-keys/src/keygen.rs' -/
@[rust_loop]
def _root_.range_keys.keygen.Checked.echo_loop
  (iter : core.ops.range.Range Std.Usize) (h : keygen.Holdings)
  (counted : alloc.vec.Vec Std.U8) (headers : alloc.vec.Vec Std.U8)
  (good : Bool) :
  Result (keygen.Holdings × (alloc.vec.Vec Std.U8) × Bool)
  := do
  loop
    (fun (iter1, headers1, good1) => keygen.Checked.echo_loop.body h counted
      iter1 headers1 good1)
    (iter, headers, good)

/-- [range_keys::keygen::{range_keys::keygen::Checked}::echo]:
    Source: 'range-keys/src/keygen.rs' -/
def _root_.range_keys.keygen.Checked.echo
  (self : keygen.Checked) (group : shape.Group) (request : Slice Std.U8) :
  Result (core.result.Result (keygen.DealEchoed × (alloc.vec.Vec Std.U8))
    Abort)
  := do
  let r ← echo.Session.on self.session group
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let i := Slice.len request
    if i < 32#usize
    then ok (core.result.Result.Err Abort.Malformed)
    else
      let s ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) request
          { start := 32#usize }
      let counted ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
      let i1 := alloc.vec.Vec.len counted
      let i2 ← group.f + 1#usize
      if i1 < i2
      then ok (core.result.Result.Err Abort.Dealers)
      else
        let s1 := alloc.vec.Vec.deref counted
        let b ← nilas.list.List.rising group.list s1
        if b
        then
          let i3 := alloc.vec.Vec.len counted
          let (h, headers, good) ←
            keygen.Checked.echo_loop { start := 0#usize, «end» := i3 }
              self.held counted (alloc.vec.Vec.new Std.U8) true
          if good
          then
            let a ← nilas.commit.salt_from request 0#usize
            let s2 := alloc.vec.Vec.deref counted
            let s3 := alloc.vec.Vec.deref headers
            let deal1 ← label.deal self.session.sid a s2 s3
            let reply ← echo.Links.echo self.session.links deal1
            ok (core.result.Result.Ok
              ({ session := self.session, held := h, counted, deal := deal1 },
              reply))
          else ok (core.result.Result.Err Abort.Dealers)
        else ok (core.result.Result.Err Abort.Dealers)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (keygen.DealEchoed × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
      Abort) residual

/-- [range_keys::keygen::{range_keys::keygen::DealEchoed}::spares]: loop body 0:
    Source: 'range-keys/src/keygen.rs' -/
@[rust_loop_body]
def _root_.range_keys.keygen.DealEchoed.spares_loop.body
  (s : shape.Shape) (h : keygen.Holdings) (v : alloc.vec.Vec Std.U8)
  (a : Array Std.U8 64#usize) (group : shape.Group)
  (iter : core.ops.range.Range Std.Usize) (values : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (keygen.Holdings × (alloc.vec.Vec Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (h, values))
  | some j =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) v j
    let v1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes))) 
        h.points
    let i1 ← lift (UScalar.cast .Usize i)
    let i2 ← i1 - 1#usize
    let v2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U32)) v1 i2
    let s1 := alloc.vec.Vec.deref v2
    let values1 ← keygen.spot_values group s a i s1 values
    ok (cont (iter1, values1))

/-- [range_keys::keygen::{range_keys::keygen::DealEchoed}::spares]: loop 0:
    Source: 'range-keys/src/keygen.rs' -/
@[rust_loop]
def _root_.range_keys.keygen.DealEchoed.spares_loop
  (iter : core.ops.range.Range Std.Usize) (s : shape.Shape)
  (h : keygen.Holdings) (v : alloc.vec.Vec Std.U8) (a : Array Std.U8 64#usize)
  (group : shape.Group) (values : alloc.vec.Vec Std.U32) :
  Result (keygen.Holdings × (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, values1) => keygen.DealEchoed.spares_loop.body s h v a group
      iter1 values1)
    (iter, values)

/-- [range_keys::keygen::{range_keys::keygen::DealEchoed}::spares]:
    Source: 'range-keys/src/keygen.rs' -/
def _root_.range_keys.keygen.DealEchoed.spares
  (self : keygen.DealEchoed) (group : shape.Group) (tags : Slice Std.U8) :
  Result (core.result.Result (keygen.Spared × (alloc.vec.Vec Std.U8)) Abort)
  := do
  let r ← echo.Session.on self.session group
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let r1 ← echo.Links.hold self.session.links group self.deal tags
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let i ← shape.Shape.spares self.session.shape
      let i1 ← shape.SEED * i
      let each ← i1 + shape.SPOT_TESTS
      let i2 := alloc.vec.Vec.len self.counted
      let i3 ← each * i2
      let values := alloc.vec.Vec.with_capacity Std.U32 i3
      let i4 := alloc.vec.Vec.len self.counted
      let (h, values1) ←
        keygen.DealEchoed.spares_loop { start := 0#usize, «end» := i4 }
          self.session.shape self.held self.counted self.deal group values
      let s := alloc.vec.Vec.deref values1
      let reply ← wire.put_values (alloc.vec.Vec.new Std.U8) s
      let _ ←
        alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
          U32.Insts.ZeroizeDefaultIsZeroes) values1
      ok (core.result.Result.Ok ({ self with held := h }, reply))
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (keygen.Spared × (alloc.vec.Vec Std.U8)) (core.convert.FromSame Abort)
        residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (keygen.Spared × (alloc.vec.Vec Std.U8)) (core.convert.FromSame Abort)
      residual

/-- [range_keys::keygen::inside]: loop body 0:
    Source: 'range-keys/src/keygen.rs' -/
@[rust_loop_body]
def _root_.range_keys.keygen.inside_loop.body
  (part : Slice Std.U8) (whole : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize) (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done good)
  | some j =>
    let i ← Slice.index_usize part j
    let o1 ← nilas.list.place_of whole i
    let b := core.option.Option.is_none o1
    if b
    then ok (cont (iter1, false))
    else ok (cont (iter1, good))

/-- [range_keys::keygen::inside]: loop 0:
    Source: 'range-keys/src/keygen.rs' -/
@[rust_loop]
def _root_.range_keys.keygen.inside_loop
  (iter : core.ops.range.Range Std.Usize) (part : Slice Std.U8)
  (whole : Slice Std.U8) (good : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, good1) => keygen.inside_loop.body part whole iter1 good1)
    (iter, good)

/-- [range_keys::keygen::inside]:
    Source: 'range-keys/src/keygen.rs' -/
def _root_.range_keys.keygen.inside
  (part : Slice Std.U8) (whole : Slice Std.U8) : Result Bool := do
  let i := Slice.len part
  keygen.inside_loop { start := 0#usize, «end» := i } part whole true

/-- [range_keys::keygen::distinct]: loop body 0:
    Source: 'range-keys/src/keygen.rs' -/
@[rust_loop_body]
def _root_.range_keys.keygen.distinct_loop.body
  (parties : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (seen : Array Bool 256#usize) (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Bool
    256#usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done good)
  | some j =>
    let i ← Slice.index_usize parties j
    let i1 ← lift (UScalar.cast .Usize i)
    let b ← Array.index_usize seen i1
    let good1 ← if b
                then ok false
                else ok good
    let i2 ← Slice.index_usize parties j
    let i3 ← lift (UScalar.cast .Usize i2)
    let a ← Array.update seen i3 true
    ok (cont (iter1, a, good1))

/-- [range_keys::keygen::distinct]: loop 0:
    Source: 'range-keys/src/keygen.rs' -/
@[rust_loop]
def _root_.range_keys.keygen.distinct_loop
  (iter : core.ops.range.Range Std.Usize) (parties : Slice Std.U8)
  (seen : Array Bool 256#usize) (good : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, seen1, good1) => keygen.distinct_loop.body parties iter1 seen1
      good1)
    (iter, seen, good)

/-- [range_keys::keygen::distinct]:
    Source: 'range-keys/src/keygen.rs' -/
def _root_.range_keys.keygen.distinct (parties : Slice Std.U8) : Result Bool := do
  let seen := Array.repeat 256#usize false
  let i := Slice.len parties
  keygen.distinct_loop { start := 0#usize, «end» := i } parties seen true

/-- [range_keys::keygen::{range_keys::keygen::Plan}::decode]:
    Source: 'range-keys/src/keygen.rs' -/
def _root_.range_keys.keygen.Plan.decode
  (group : shape.Group) (shape1 : shape.Shape) (counted : Slice Std.U8)
  (bytes : Slice Std.U8) :
  Result (core.result.Result keygen.Plan Abort)
  := do
  let i ← shape.KEY_BODY_LEN
  let i1 ← i + group.f
  let «at» ← i1 + 1#usize
  let i2 := Slice.len bytes
  let i3 ← «at» + 1#usize
  if i2 < i3
  then ok (core.result.Result.Err Abort.Malformed)
  else
    let i4 ← «at» + 1#usize
    let i5 ← Slice.index_usize bytes «at»
    let i6 ← lift (UScalar.cast .Usize i5)
    let «end» ← i4 + i6
    let i7 := Slice.len bytes
    let i8 ← Slice.index_usize bytes «at»
    let i9 ← lift (UScalar.cast .Usize i8)
    let i10 ← shape.Shape.usable shape1 group i9
    let i11 ← 32#usize * i10
    let i12 ← «end» + i11
    if i7 != i12
    then ok (core.result.Result.Err Abort.Malformed)
    else
      let sum ← nilas.vector.get_vector bytes 0#usize nilas.vector.Q_BITS
      let s ← lift (Array.to_slice sum)
      let b ← nilas.vector.below_q s nilas.suite.K
      if b
      then
        let i13 ← shape.KEY_BODY_LEN
        let s1 ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) bytes
            { start := i13, «end» := «at» }
        let makers ← alloc.slice.Slice.to_vec core.clone.CloneU8 s1
        let i14 ← «at» + 1#usize
        let s2 ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) bytes
            { start := i14, «end» }
        let passing ← alloc.slice.Slice.to_vec core.clone.CloneU8 s2
        let s3 := alloc.vec.Vec.deref makers
        let b1 ← nilas.list.List.rising group.list s3
        let apart : Bool ←
          if b1
          then let s4 := alloc.vec.Vec.deref passing
               keygen.distinct s4
          else ok false
        if apart
        then
          let s4 := alloc.vec.Vec.deref makers
          let s5 := alloc.vec.Vec.deref passing
          let b2 ← keygen.inside s4 s5
          if b2
          then
            let s6 := alloc.vec.Vec.deref passing
            let b3 ← keygen.inside s6 counted
            if b3
            then
              let s7 ←
                core.slice.index.Slice.index
                  (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) bytes
                  { start := «end» }
              let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 s7
              ok (core.result.Result.Ok { passing, makers, sum, marks := v })
            else ok (core.result.Result.Err Abort.Dealers)
          else ok (core.result.Result.Err Abort.Dealers)
        else ok (core.result.Result.Err Abort.Dealers)
      else ok (core.result.Result.Err Abort.Malformed)

/-- [range_keys::keygen::{range_keys::keygen::Spared}::echo]:
    Source: 'range-keys/src/keygen.rs' -/
def _root_.range_keys.keygen.Spared.echo
  (self : keygen.Spared) (group : shape.Group) (request : Slice Std.U8) :
  Result (core.result.Result (keygen.PlanEchoed × (alloc.vec.Vec Std.U8))
    Abort)
  := do
  let r ← echo.Session.on self.session group
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let s := alloc.vec.Vec.deref self.counted
    let r1 ← keygen.Plan.decode group self.session.shape s request
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let digest ← label.plan self.deal request
      let reply ← echo.Links.echo self.session.links digest
      ok (core.result.Result.Ok ({ earlier := self, plan := val, digest },
        reply))
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (keygen.PlanEchoed × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
        Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (keygen.PlanEchoed × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
      Abort) residual

/-- [range_keys::keygen::gather]: loop body 0:
    Source: 'range-keys/src/keygen.rs' -/
@[rust_loop_body]
def _root_.range_keys.keygen.gather_loop.body
  (held : keygen.Holdings) (layout : lot.Layout) (v : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (share1 : alloc.vec.Vec Std.U32)
  (openings : alloc.vec.Vec Std.U32) (digests : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32) × (alloc.vec.Vec Std.U32) × (alloc.vec.Vec Std.U8))
    ((alloc.vec.Vec Std.U32) × (alloc.vec.Vec Std.U32) × (alloc.vec.Vec
    Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (share1, openings, digests))
  | some j =>
    let (i, a) ← lot.Layout.place layout v j
    let i1 ← shape.LOT
    let «at» ← i1 * a
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut share1)
    let v1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)))
        held.points
    let i2 ← lift (UScalar.cast .Usize i)
    let i3 ← i2 - 1#usize
    let v2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U32)) v1 i3
    let i4 ← 2#usize * shape.SEED
    let i5 ← «at» + i4
    let i6 ← shape.LOT
    let i7 ← «at» + i6
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U32)
        v2 { start := i5, «end» := i7 }
    let s2 ← share.add_values s s1
    let v3 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)))
        held.points
    let i8 ← lift (UScalar.cast .Usize i)
    let i9 ← i8 - 1#usize
    let v4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U32)) v3 i9
    let i10 ← «at» + shape.SEED
    let i11 ← 2#usize * shape.SEED
    let i12 ← «at» + i11
    let s3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U32)
        v4 { start := i10, «end» := i12 }
    let openings1 ←
      alloc.vec.Vec.extend_from_slice core.clone.CloneU32 openings s3
    let i13 ← lift (UScalar.cast .Usize i)
    let i14 ← i13 - 1#usize
    let v5 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U8)) held.digests i14
    let i15 ← 64#usize * a
    let i16 ← 64#usize * a
    let i17 ← i16 + 64#usize
    let s4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
        v5 { start := i15, «end» := i17 }
    let digests1 ←
      alloc.vec.Vec.extend_from_slice core.clone.CloneU8 digests s4
    let share2 := deref_mut_back s2
    ok (cont (iter1, share2, openings1, digests1))

/-- [range_keys::keygen::gather]: loop 0:
    Source: 'range-keys/src/keygen.rs' -/
@[rust_loop]
def _root_.range_keys.keygen.gather_loop
  (iter : core.ops.range.Range Std.Usize) (held : keygen.Holdings)
  (layout : lot.Layout) (v : Std.Usize) (share1 : alloc.vec.Vec Std.U32)
  (openings : alloc.vec.Vec Std.U32) (digests : alloc.vec.Vec Std.U8) :
  Result ((alloc.vec.Vec Std.U32) × (alloc.vec.Vec Std.U32) × (alloc.vec.Vec
    Std.U8))
  := do
  loop
    (fun (iter1, share2, openings1, digests1) => keygen.gather_loop.body held
      layout v iter1 share2 openings1 digests1)
    (iter, share1, openings, digests)

/-- [range_keys::keygen::gather]:
    Source: 'range-keys/src/keygen.rs' -/
def _root_.range_keys.keygen.gather
  (group : shape.Group) (held : keygen.Holdings) (layout : lot.Layout)
  (marks : Slice Std.U8) (v : Std.Usize) :
  Result signer.Nonce
  := do
  let i ← 2#usize * shape.SEED
  let i1 ← shape.LOT
  let i2 ← i1 - i
  let share1 ← alloc.vec.from_elem core.clone.CloneU32 0#u32 i2
  let i3 ← group.f + 1#usize
  let i4 ← shape.SEED * i3
  let openings := alloc.vec.Vec.with_capacity Std.U32 i4
  let i5 ← group.f + 1#usize
  let (share2, openings1, digests) ←
    keygen.gather_loop { start := 0#usize, «end» := i5 } held layout v share1
      openings (alloc.vec.Vec.new Std.U8)
  let s := alloc.vec.Vec.deref digests
  let a ← label.group s
  let i6 ← 32#usize * v
  let a1 ← nilas.commit.salt_from marks i6
  signer.Nonce.new share2 openings1 a a1

/-- [range_keys::keygen::{range_keys::keygen::PlanEchoed}::open]: loop body 0:
    Source: 'range-keys/src/keygen.rs' -/
@[rust_loop_body]
def _root_.range_keys.keygen.PlanEchoed.open_loop0.body
  (deal1 : Array Std.U8 64#usize) (v : alloc.vec.Vec Std.U8)
  (group : shape.Group) (s : shape.Shape) (held : keygen.Holdings)
  (iter : core.ops.range.Range Std.Usize)
  (share1 : zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  (openings : alloc.vec.Vec Std.U32) (lots : alloc.vec.Vec Std.Usize)
  (digests : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec Std.U32)) × (alloc.vec.Vec Std.U32) × (alloc.vec.Vec
    Std.Usize) × (alloc.vec.Vec Std.U8)) (keygen.Holdings × (zeroize.Zeroizing
    (alloc.vec.Vec Std.U32)) × (alloc.vec.Vec Std.U32) × (alloc.vec.Vec
    Std.Usize) × (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (held, share1, openings, lots, digests))
  | some j =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) v j
    let i1 ← lift (UScalar.cast .Usize i)
    let i2 ← lift (UScalar.cast .U8 i1)
    let s1 ← lot.sort group s deal1 i2
    let (v1, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) share1
    let (s2, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v1)
    let v2 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)))
        held.points
    let i3 ← i1 - 1#usize
    let v3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U32)) v2 i3
    let i4 ← shape.LOT
    let i5 ← i4 * s1.key
    let i6 ← 2#usize * shape.SEED
    let i7 ← i5 + i6
    let i8 ← shape.LOT
    let i9 ← i8 * s1.key
    let i10 ← shape.LOT
    let i11 ← i9 + i10
    let s3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U32)
        v3 { start := i7, «end» := i11 }
    let s4 ← share.add_values s2 s3
    let v4 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)))
        held.points
    let i12 ← i1 - 1#usize
    let v5 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U32)) v4 i12
    let i13 ← shape.LOT
    let i14 ← i13 * s1.key
    let i15 ← i14 + shape.SEED
    let i16 ← shape.LOT
    let i17 ← i16 * s1.key
    let i18 ← 2#usize * shape.SEED
    let i19 ← i17 + i18
    let s5 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U32)
        v5 { start := i15, «end» := i19 }
    let openings1 ←
      alloc.vec.Vec.extend_from_slice core.clone.CloneU32 openings s5
    let i20 ← i1 - 1#usize
    let v6 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U8)) held.digests i20
    let i21 ← 64#usize * s1.key
    let i22 ← 64#usize * s1.key
    let i23 ← i22 + 64#usize
    let s6 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
        v6 { start := i21, «end» := i23 }
    let digests1 ←
      alloc.vec.Vec.extend_from_slice core.clone.CloneU8 digests s6
    let lots1 ← alloc.vec.Vec.push lots s1.key
    let v7 := deref_mut_back1 s4
    let share2 := deref_mut_back v7
    ok (cont (iter1, share2, openings1, lots1, digests1))

/-- [range_keys::keygen::{range_keys::keygen::PlanEchoed}::open]: loop 0:
    Source: 'range-keys/src/keygen.rs' -/
@[rust_loop]
def _root_.range_keys.keygen.PlanEchoed.open_loop0
  (iter : core.ops.range.Range Std.Usize) (deal1 : Array Std.U8 64#usize)
  (v : alloc.vec.Vec Std.U8) (group : shape.Group) (s : shape.Shape)
  (held : keygen.Holdings) (share1 : zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  (openings : alloc.vec.Vec Std.U32) (lots : alloc.vec.Vec Std.Usize)
  (digests : alloc.vec.Vec Std.U8) :
  Result (keygen.Holdings × (zeroize.Zeroizing (alloc.vec.Vec Std.U32)) ×
    (alloc.vec.Vec Std.U32) × (alloc.vec.Vec Std.Usize) × (alloc.vec.Vec
    Std.U8))
  := do
  loop
    (fun (iter1, share2, openings1, lots1, digests1) =>
      keygen.PlanEchoed.open_loop0.body deal1 v group s held iter1 share2
      openings1 lots1 digests1)
    (iter, share1, openings, lots, digests)

/-- [range_keys::keygen::{range_keys::keygen::PlanEchoed}::open]: loop body 1:
    Source: 'range-keys/src/keygen.rs' -/
@[rust_loop_body]
def _root_.range_keys.keygen.PlanEchoed.open_loop1.body
  (v : alloc.vec.Vec Std.U8) (group : shape.Group) (held : keygen.Holdings)
  (v1 : alloc.vec.Vec Std.U8) (v2 : alloc.vec.Vec (alloc.vec.Vec Std.Usize))
  (i : Std.Usize) (i1 : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (nonces : alloc.vec.Vec signer.Nonce) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    signer.Nonce)) (alloc.vec.Vec signer.Nonce))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done nonces)
  | some v3 =>
    let s := alloc.vec.Vec.deref v
    let n ←
      keygen.gather group held
        { dealers := v1, kept := v2, nonces := i, width := i1 } s v3
    let nonces1 ← alloc.vec.Vec.push nonces n
    ok (cont (iter1, nonces1))

/-- [range_keys::keygen::{range_keys::keygen::PlanEchoed}::open]: loop 1:
    Source: 'range-keys/src/keygen.rs' -/
@[rust_loop]
def _root_.range_keys.keygen.PlanEchoed.open_loop1
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U8)
  (group : shape.Group) (held : keygen.Holdings) (v1 : alloc.vec.Vec Std.U8)
  (v2 : alloc.vec.Vec (alloc.vec.Vec Std.Usize)) (i : Std.Usize)
  (i1 : Std.Usize) (nonces : alloc.vec.Vec signer.Nonce) :
  Result (alloc.vec.Vec signer.Nonce)
  := do
  loop
    (fun (iter1, nonces1) => keygen.PlanEchoed.open_loop1.body v group held v1
      v2 i i1 iter1 nonces1)
    (iter, nonces)

/-- [range_keys::keygen::{range_keys::keygen::PlanEchoed}::open]:
    Source: 'range-keys/src/keygen.rs' -/
def _root_.range_keys.keygen.PlanEchoed.open
  (self : keygen.PlanEchoed) (group : shape.Group) (tags : Slice Std.U8) :
  Result (core.result.Result (keygen.KeyOpened × (alloc.vec.Vec Std.U8)) Abort)
  := do
  let r ← echo.Session.on self.earlier.session group
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let r1 ← echo.Links.hold self.earlier.session.links group self.digest tags
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let i ← 2#usize * shape.SEED
      let i1 ← shape.LOT
      let i2 ← i1 - i
      let v ← alloc.vec.from_elem core.clone.CloneU32 0#u32 i2
      let share1 ←
        zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
          (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) v
      let i3 := alloc.vec.Vec.len self.plan.makers
      let i4 ← shape.SEED * i3
      let openings := alloc.vec.Vec.with_capacity Std.U32 i4
      let i5 := alloc.vec.Vec.len self.plan.makers
      let (held, share2, openings1, lots, digests) ←
        keygen.PlanEchoed.open_loop0 { start := 0#usize, «end» := i5 }
          self.earlier.deal self.plan.makers group self.earlier.session.shape
          self.earlier.held share1 openings (alloc.vec.Vec.new Std.Usize)
          (alloc.vec.Vec.new Std.U8)
      let s := alloc.vec.Vec.deref self.plan.passing
      let layout ←
        lot.Layout.new group self.earlier.session.shape self.earlier.deal s
      let nonces ←
        keygen.PlanEchoed.open_loop1
          { start := 0#usize, «end» := layout.nonces } self.plan.marks group
          held layout.dealers layout.kept layout.nonces layout.width
          (alloc.vec.Vec.new signer.Nonce)
      let s1 := alloc.vec.Vec.deref openings1
      let reply ← wire.put_values (alloc.vec.Vec.new Std.U8) s1
      let _ ←
        alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
          U32.Insts.ZeroizeDefaultIsZeroes) openings1
      ok (core.result.Result.Ok
        ({
           session := self.earlier.session,
           plan := self.plan,
           digest := self.digest,
           lots,
           digests,
           share := share2,
           layout,
           nonces
         }, reply))
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (keygen.KeyOpened × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
        Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (keygen.KeyOpened × (alloc.vec.Vec Std.U8)) (core.convert.FromSame Abort)
      residual

/-- [range_keys::keygen::{range_keys::keygen::KeyOpened}::vouch_unsigned]:
    Source: 'range-keys/src/keygen.rs' -/
def _root_.range_keys.keygen.KeyOpened.vouch_unsigned
  (self : keygen.KeyOpened) (group : shape.Group) («public» : Slice Std.U8)
  (openings : Slice Std.U8) :
  Result (core.result.Result (signer.Signer × (alloc.vec.Vec Std.U8)) Abort)
  := do
  let r ← echo.Session.on self.session group
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let i ← lift (UScalar.cast .U8 self.session.links.me)
    let s ← nilas.list.List.key group.list i
    let b ← wire.equal s «public»
    if b
    then
      let s1 := alloc.vec.Vec.deref self.plan.makers
      let s2 := alloc.vec.Vec.deref self.lots
      let s3 := alloc.vec.Vec.deref self.digests
      let r1 ← lot.open_key self.session.sid s1 s2 s3 openings self.plan.sum
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let pk ← keygen.public_key group val
        let s4 := alloc.vec.Vec.deref pk
        let statement ← card.statement group s4 self.session.terms
        let v ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
            (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
            U32.Insts.ZeroizeDefaultIsZeroes)) self.share
        let s5 := alloc.vec.Vec.deref v
        let s6 ←
          signer.Signer.new self.session self.digest pk s5 self.layout
            self.nonces
        ok (core.result.Result.Ok (s6, statement))
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (signer.Signer × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
          Abort) residual
    else ok (core.result.Result.Err Abort.Identity)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (signer.Signer × (alloc.vec.Vec Std.U8)) (core.convert.FromSame Abort)
      residual

/-- [range_keys::keygen::{range_keys::keygen::KeyOpened}::vouch]:
    Source: 'range-keys/src/keygen.rs' -/
def _root_.range_keys.keygen.KeyOpened.vouch
  (self : keygen.KeyOpened) (group : shape.Group) (identity : keygen.Identity)
  (openings : Slice Std.U8) (rnd : Array Std.U8 32#usize) :
  Result (core.result.Result (signer.Signer × (alloc.vec.Vec Std.U8)) Abort)
  := do
  let s ← nilas.certificate.Identity.public_key identity
  let r ← keygen.KeyOpened.vouch_unsigned self group s openings
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (signer1, statement) := val
    let s1 ← lift (Array.to_slice card.VOUCH)
    let s2 := alloc.vec.Vec.deref statement
    let r1 ← keygen.sign identity s1 s2 rnd
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      ok (core.result.Result.Ok (signer1, val1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (signer.Signer × (alloc.vec.Vec Std.U8)) (core.convert.FromSame Abort)
        residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (signer.Signer × (alloc.vec.Vec Std.U8)) (core.convert.FromSame Abort)
      residual

end range_keys
