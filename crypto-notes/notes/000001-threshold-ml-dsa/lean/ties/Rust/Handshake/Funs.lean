-- Written by code/translate.sh from the crate chain-handshake. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Handshake.Types
import Rust.Handshake.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace chain_handshake

variable [X : Ext]

/-- Trait implementation: [zeroize::{impl zeroize::Zeroize for Z}]
    Source: 'zeroize/src/lib.rs' -/
@[reducible]
def _root_.chain_handshake.zeroize.Zeroize.Blanket {Z : Type} (DefaultIsZeroesInst :
  zeroize.DefaultIsZeroes Z) : zeroize.Zeroize Z := {
  zeroize := zeroize.Zeroize.Blanket.zeroize DefaultIsZeroesInst
}

/-- Trait implementation: [zeroize::{impl zeroize::DefaultIsZeroes for u8}]
    Source: 'zeroize/src/lib.rs' -/
@[reducible]
def _root_.chain_handshake.U8.Insts.ZeroizeDefaultIsZeroes : zeroize.DefaultIsZeroes Std.U8 := {
  coremarkerCopyInst := core.marker.CopyU8
  coredefaultDefaultInst := core.default.DefaultU8
}

/-- [chain_handshake::composite::MLKEM_EK]
    Source: 'handshake/src/composite.rs' -/
@[global_simps, irreducible] def _root_.chain_handshake.composite.MLKEM_EK : Std.Usize := 1568#usize

/-- [chain_handshake::composite::MLKEM_CT]
    Source: 'handshake/src/composite.rs' -/
@[global_simps, irreducible] def _root_.chain_handshake.composite.MLKEM_CT : Std.Usize := 1568#usize

/-- [chain_handshake::composite::EK]
    Source: 'handshake/src/composite.rs' -/
@[global_simps, irreducible]
def _root_.chain_handshake.composite.EK : Result Std.Usize := composite.MLKEM_EK + 133#usize

/-- [chain_handshake::composite::CT]
    Source: 'handshake/src/composite.rs' -/
@[global_simps, irreducible]
def _root_.chain_handshake.composite.CT : Result Std.Usize := composite.MLKEM_CT + 133#usize

/-- [chain_handshake::composite::LABEL]
    Source: 'handshake/src/composite.rs' -/
@[global_simps, irreducible]
def _root_.chain_handshake.composite.LABEL : Array Std.U8 14#usize :=
  Array.make 14#usize [
    77#u8, 76#u8, 75#u8, 69#u8, 77#u8, 49#u8, 48#u8, 50#u8, 52#u8, 45#u8,
    80#u8, 53#u8, 50#u8, 49#u8
    ]

/-- [chain_handshake::composite::{impl core::ops::drop::Drop for chain_handshake::composite::Secret}::drop]:
    Source: 'handshake/src/composite.rs' -/
def _root_.chain_handshake.composite.Secret.Insts.CoreOpsDropDrop.drop
  (self : composite.Secret) : Result composite.Secret := do
  let a ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) self.mlkem
  let a1 ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) self.scalar
  ok { self with mlkem := a, scalar := a1 }

/-- Trait implementation: [chain_handshake::composite::{impl core::ops::drop::Drop for chain_handshake::composite::Secret}]
    Source: 'handshake/src/composite.rs' -/
@[reducible]
def _root_.chain_handshake.composite.Secret.Insts.CoreOpsDropDrop : core.ops.drop.Drop
  composite.Secret := {
  drop := composite.Secret.Insts.CoreOpsDropDrop.drop
}

/-- [chain_handshake::composite::part]: loop body 0:
    Source: 'handshake/src/composite.rs' -/
@[rust_loop_body]
def _root_.chain_handshake.composite.part_loop.body
  {N : Std.Usize} (input : Slice Std.U8) («at» : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : Array Std.U8 N) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U8 N))
    (Array Std.U8 N))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← «at» + i
    let i2 ← Slice.index_usize input i1
    let a ← Array.update out i i2
    ok (cont (iter1, a))

/-- [chain_handshake::composite::part]: loop 0:
    Source: 'handshake/src/composite.rs' -/
@[rust_loop]
def _root_.chain_handshake.composite.part_loop
  {N : Std.Usize} (iter : core.ops.range.Range Std.Usize)
  (input : Slice Std.U8) («at» : Std.Usize) (out : Array Std.U8 N) :
  Result (Array Std.U8 N)
  := do
  loop
    (fun (iter1, out1) => composite.part_loop.body input «at» iter1 out1)
    (iter, out)

/-- [chain_handshake::composite::part]:
    Source: 'handshake/src/composite.rs' -/
def _root_.chain_handshake.composite.part
  (N : Std.Usize) (input : Slice Std.U8) («at» : Std.Usize) :
  Result (Array Std.U8 N)
  := do
  let out := Array.repeat N 0#u8
  composite.part_loop { start := 0#usize, «end» := N } input «at» out

/-- [chain_handshake::hash::composite_combine]:
    Source: 'handshake/src/hash.rs' -/
def _root_.chain_handshake.hash.composite_combine
  (input : Slice Std.U8) : Result (Array Std.U8 32#usize) := do
  let x ← mldsa.keccak.Xof.sha3_256
  let x1 ← mldsa.keccak.Xof.with x input
  mldsa.keccak.Xof.digest32 x1

/-- [chain_handshake::composite::combine]:
    Source: 'handshake/src/composite.rs' -/
def _root_.chain_handshake.composite.combine
  (shared_m : Array Std.U8 32#usize) (shared_t : Array Std.U8 66#usize)
  (ct_t : Array Std.U8 133#usize) (pk_t : Array Std.U8 133#usize) :
  Result (Array Std.U8 32#usize)
  := do
  let i ← 32#usize + 66#usize
  let i1 ← 2#usize * 133#usize
  let i2 ← i + i1
  let s ← lift (Array.to_slice composite.LABEL)
  let i3 := Slice.len s
  let i4 ← i2 + i3
  let input := alloc.vec.Vec.with_capacity Std.U8 i4
  let s1 ← lift (Array.to_slice shared_m)
  let input1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 input s1
  let s2 ← lift (Array.to_slice shared_t)
  let input2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 input1 s2
  let s3 ← lift (Array.to_slice ct_t)
  let input3 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 input2 s3
  let s4 ← lift (Array.to_slice pk_t)
  let input4 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 input3 s4
  let s5 ← lift (Array.to_slice composite.LABEL)
  let input5 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 input4 s5
  let s6 := alloc.vec.Vec.deref input5
  let shared ← hash.composite_combine s6
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) input5
  ok shared

/-- [chain_handshake::hash::composite_expand]:
    Source: 'handshake/src/hash.rs' -/
def _root_.chain_handshake.hash.composite_expand
  (seed : Array Std.U8 32#usize) : Result (Array Std.U8 162#usize) := do
  let out := Array.repeat 162#usize 0#u8
  let x ← mldsa.keccak.Xof.shake256
  let s ← lift (Array.to_slice seed)
  let x1 ← mldsa.keccak.Xof.with x s
  let s1 ← mldsa.keccak.Xof.finish x1
  let (s2, to_slice_mut_back) ← lift (Array.to_slice_mut out)
  let (_, s3) ← mldsa.keccak.Stream.squeeze s1 s2
  ok (to_slice_mut_back s3)

/-- [chain_handshake::composite::generate]:
    Source: 'handshake/src/composite.rs' -/
def _root_.chain_handshake.composite.generate
  (seed : Array Std.U8 32#usize) :
  Result (composite.Secret × (Array Std.U8 1701#usize))
  := do
  let expanded ← hash.composite_expand seed
  let s ← lift (Array.to_slice expanded)
  let mlkem ← composite.part 64#usize s 0#usize
  let s1 ← lift (Array.to_slice expanded)
  let scalar ← composite.part 98#usize s1 64#usize
  let pk_m ← ext.mlkem_public mlkem
  let point ← ext.p521_base scalar
  let _ ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) expanded
  let «public» := Array.repeat 1701#usize 0#u8
  let (s2, index_mut_back) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) «public»
      { «end» := composite.MLKEM_EK }
  let s3 ← lift (Array.to_slice pk_m)
  let s4 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s2 s3
  let public1 := index_mut_back s4
  let (s5, index_mut_back1) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)) public1
      { start := composite.MLKEM_EK }
  let s6 ← lift (Array.to_slice point)
  let s7 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s5 s6
  let public2 := index_mut_back1 s7
  ok ({ mlkem, scalar, point }, public2)

/-- [chain_handshake::composite::encapsulate]:
    Source: 'handshake/src/composite.rs' -/
def _root_.chain_handshake.composite.encapsulate
  («public» : Array Std.U8 1701#usize) (coins : Array Std.U8 130#usize) :
  Result (Option ((Array Std.U8 1701#usize) × (Array Std.U8 32#usize)))
  := do
  let s ← lift (Array.to_slice «public»)
  let pk_m ← composite.part 1568#usize s 0#usize
  let s1 ← lift (Array.to_slice «public»)
  let pk_t ← composite.part 133#usize s1 composite.MLKEM_EK
  let b ← ext.p521_valid pk_t
  if b
  then
    let s2 ← lift (Array.to_slice coins)
    let m ← composite.part 32#usize s2 0#usize
    let encapsulated ← ext.mlkem_encaps pk_m m
    let _ ←
      Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes) m
    let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch encapsulated
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let (ct_m, shared_m) := val
      let s3 ← lift (Array.to_slice coins)
      let scalar ← composite.part 98#usize s3 32#usize
      let ct_t ← ext.p521_base scalar
      let o ← ext.p521 scalar pk_t
      match o with
      | none =>
        let _ ←
          Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
            U8.Insts.ZeroizeDefaultIsZeroes) scalar
        let _ ←
          Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
            U8.Insts.ZeroizeDefaultIsZeroes) shared_m
        ok none
      | some shared_t =>
        let shared ← composite.combine shared_m shared_t ct_t pk_t
        let _ ←
          Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
            U8.Insts.ZeroizeDefaultIsZeroes) scalar
        let _ ←
          Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
            U8.Insts.ZeroizeDefaultIsZeroes) shared_m
        let _ ←
          Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
            U8.Insts.ZeroizeDefaultIsZeroes) shared_t
        let ciphertext := Array.repeat 1701#usize 0#u8
        let (s4, index_mut_back) ←
          core.array.Array.index_mut (core.ops.index.IndexMutSlice
            (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) ciphertext
            { «end» := composite.MLKEM_CT }
        let s5 ← lift (Array.to_slice ct_m)
        let s6 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s4 s5
        let ciphertext1 := index_mut_back s6
        let (s7, index_mut_back1) ←
          core.array.Array.index_mut (core.ops.index.IndexMutSlice
            (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8))
            ciphertext1 { start := composite.MLKEM_CT }
        let s8 ← lift (Array.to_slice ct_t)
        let s9 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s7 s8
        let ciphertext2 := index_mut_back1 s9
        ok (some (ciphertext2, shared))
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
        ((Array Std.U8 1701#usize) × (Array Std.U8 32#usize)) residual
  else ok none

/-- [chain_handshake::composite::decapsulate]:
    Source: 'handshake/src/composite.rs' -/
def _root_.chain_handshake.composite.decapsulate
  (secret : composite.Secret) (ciphertext : Array Std.U8 1701#usize) :
  Result (Option (Array Std.U8 32#usize))
  := do
  let s ← lift (Array.to_slice ciphertext)
  let ct_m ← composite.part 1568#usize s 0#usize
  let s1 ← lift (Array.to_slice ciphertext)
  let ct_t ← composite.part 133#usize s1 composite.MLKEM_CT
  let b ← ext.p521_valid ct_t
  if b
  then
    let o ← ext.p521 secret.scalar ct_t
    let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let shared_m ← ext.mlkem_decaps secret.mlkem ct_m
      let shared ← composite.combine shared_m val ct_t secret.point
      let _ ←
        Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes) shared_m
      let _ ←
        Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes) val
      ok (some shared)
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
        (Array Std.U8 32#usize) residual
  else ok none

/-- [chain_handshake::forms::frame]: loop body 0:
    Source: 'handshake/src/forms.rs' -/
@[rust_loop_body]
def _root_.chain_handshake.forms.frame_loop.body
  (out : alloc.vec.Vec Std.U8) (rest : Std.Usize) :
  Result (ControlFlow ((alloc.vec.Vec Std.U8) × Std.Usize) ((alloc.vec.Vec
    Std.U8) × Std.Usize))
  := do
  if rest >= 128#usize
  then
    let i ← rest % 128#usize
    let i1 ← i + 128#usize
    let i2 ← lift (UScalar.cast .U8 i1)
    let out1 ← alloc.vec.Vec.push out i2
    let rest1 ← rest / 128#usize
    ok (cont (out1, rest1))
  else ok (done (out, rest))

/-- [chain_handshake::forms::frame]: loop 0:
    Source: 'handshake/src/forms.rs' -/
@[rust_loop]
def _root_.chain_handshake.forms.frame_loop
  (out : alloc.vec.Vec Std.U8) (rest : Std.Usize) :
  Result ((alloc.vec.Vec Std.U8) × Std.Usize)
  := do
  loop
    (fun (out1, rest1) => forms.frame_loop.body out1 rest1)
    (out, rest)

/-- [chain_handshake::forms::frame]:
    Source: 'handshake/src/forms.rs' -/
def _root_.chain_handshake.forms.frame
  («namespace» : Slice Std.U8) (message : Slice Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let rest := Slice.len «namespace»
  let (out, rest1) ← forms.frame_loop (alloc.vec.Vec.new Std.U8) rest
  let i ← lift (UScalar.cast .U8 rest1)
  let out1 ← alloc.vec.Vec.push out i
  let out2 ←
    alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 «namespace»
  alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out2 message

/-- [chain_handshake::forms::agreed]:
    Source: 'handshake/src/forms.rs' -/
def _root_.chain_handshake.forms.agreed
  (first : alloc.vec.Vec Std.U8) (second : Slice Std.U8) (valid : Bool) :
  Result (Option (alloc.vec.Vec Std.U8))
  := do
  if valid
  then
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice Std.U8)
        first ()
    let b ← core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 s second
    if b
    then ok (some first)
    else
      let _ ←
        alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes) first
      ok none
  else
    let _ ←
      alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes) first
    ok none

/-- [chain_handshake::forms::passes]:
    Source: 'handshake/src/forms.rs' -/
def _root_.chain_handshake.forms.passes
  («public» : mldsa.verify.PublicKey) (framed : Slice Std.U8)
  (signature : Slice Std.U8) :
  Result Bool
  := do
  let s ← lift (Array.to_slice (Std.Array.empty Std.U8))
  mldsa.verify.PublicKey.verify «public» s framed signature

/-- [chain_handshake::forms::sign]:
    Source: 'handshake/src/forms.rs' -/
def _root_.chain_handshake.forms.sign
  (key : mldsa.sign.SigningKey) («public» : mldsa.verify.PublicKey)
  («namespace» : Slice Std.U8) (message : Slice Std.U8) :
  Result (Option (alloc.vec.Vec Std.U8))
  := do
  let framed ← forms.frame «namespace» message
  let i ← mldsa.params.Set.sig_len «public».set
  let first ← alloc.vec.from_elem core.clone.CloneU8 0#u8 i
  let i1 ← mldsa.params.Set.sig_len «public».set
  let second ← alloc.vec.from_elem core.clone.CloneU8 0#u8 i1
  let s ← lift (Array.to_slice (Std.Array.empty Std.U8))
  let s1 := alloc.vec.Vec.deref framed
  let a := Array.repeat 32#usize 0#u8
  let (s2, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut first)
  let (made, s3) ← mldsa.sign.SigningKey.sign key s s1 a s2
  let s4 ← lift (Array.to_slice (Std.Array.empty Std.U8))
  let s5 := alloc.vec.Vec.deref framed
  let a1 := Array.repeat 32#usize 0#u8
  let a2 ← core.hint.black_box a1
  let (s6, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut second)
  let (again, s7) ← mldsa.sign.SigningKey.sign key s4 s5 a2 s6
  let s8 := alloc.vec.Vec.deref framed
  let first1 := deref_mut_back s3
  let s9 := alloc.vec.Vec.deref first1
  let valid ← forms.passes «public» s8 s9
  let second1 := deref_mut_back1 s7
  let s10 := alloc.vec.Vec.deref second1
  let signature ← forms.agreed first1 s10 ((made && again) && valid)
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) second1
  ok signature

/-- [chain_handshake::forms::expand]:
    Source: 'handshake/src/forms.rs' -/
def _root_.chain_handshake.forms.expand
  (set : mldsa.params.Set) (key : Slice Std.U8) :
  Result (Option mldsa.verify.PublicKey)
  := do
  let b ← mldsa.listed.filled set key
  if b
  then mldsa.verify.PublicKey.expand set key
  else ok none

/-- [chain_handshake::forms::verify]:
    Source: 'handshake/src/forms.rs' -/
def _root_.chain_handshake.forms.verify
  («public» : mldsa.verify.PublicKey) («namespace» : Slice Std.U8)
  (message : Slice Std.U8) (signature : Slice Std.U8) :
  Result Bool
  := do
  let s ← lift (Array.to_slice (Std.Array.empty Std.U8))
  let v ← forms.frame «namespace» message
  let s1 := alloc.vec.Vec.deref v
  mldsa.verify.PublicKey.verify «public» s s1 signature

/-- [chain_handshake::hash::name]:
    Source: 'handshake/src/hash.rs' -/
def _root_.chain_handshake.hash.name (key : Slice Std.U8) : Result (Array Std.U8 48#usize) := do
  let out := Array.repeat 48#usize 0#u8
  let s ←
    lift (Array.to_slice
      (Array.make 13#usize [
        112#u8, 113#u8, 45#u8, 108#u8, 105#u8, 110#u8, 107#u8, 115#u8, 47#u8,
        110#u8, 97#u8, 109#u8, 101#u8
        ]))
  let x ← mldsa.keccak.Xof.labelled s
  let x1 ← mldsa.keccak.Xof.with x key
  let s1 ← mldsa.keccak.Xof.finish x1
  let (s2, to_slice_mut_back) ← lift (Array.to_slice_mut out)
  let (_, s3) ← mldsa.keccak.Stream.squeeze s1 s2
  ok (to_slice_mut_back s3)

/-- [chain_handshake::forms::verify_named]:
    Source: 'handshake/src/forms.rs' -/
def _root_.chain_handshake.forms.verify_named
  (set : mldsa.params.Set) («name» : Slice Std.U8) («namespace» : Slice Std.U8)
  (message : Slice Std.U8) (carried : Slice Std.U8) :
  Result Bool
  := do
  let len ← mldsa.params.Set.pk_len set
  let i := Slice.len carried
  if i < len
  then ok false
  else
    let key ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) carried
        { «end» := len }
    let a ← hash.name key
    let s ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a ()
    let b ← core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 s «name»
    if b
    then
      let b1 ← mldsa.listed.filled set key
      if b1
      then
        let s1 ← lift (Array.to_slice (Std.Array.empty Std.U8))
        let v ← forms.frame «namespace» message
        let s2 := alloc.vec.Vec.deref v
        let s3 ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) carried
            { start := len }
        mldsa.verify.verify set key s1 s2 s3
      else ok false
    else ok false

/-- [chain_handshake::forms::{chain_handshake::forms::Stock}::new]:
    Source: 'handshake/src/forms.rs' -/
def _root_.chain_handshake.forms.Stock.new
  (set : mldsa.params.Set) (seed : Array Std.U8 32#usize) (digest : Bool) :
  Result (Option forms.Stock)
  := do
  let i ← mldsa.params.Set.pk_len set
  let «public» ← alloc.vec.from_elem core.clone.CloneU8 0#u8 i
  let i1 ← mldsa.params.Set.sk_len set
  let secret ← alloc.vec.from_elem core.clone.CloneU8 0#u8 i1
  let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut «public»)
  let (s1, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut secret)
  let (made, s2, s3) ← mldsa.sign.keygen set seed s s1
  let secret1 := deref_mut_back1 s3
  let s4 := alloc.vec.Vec.deref secret1
  let key ← mldsa.sign.SigningKey.expand set s4
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) secret1
  let public1 := deref_mut_back s2
  let s5 := alloc.vec.Vec.deref public1
  let o ← mldsa.verify.PublicKey.expand set s5
  match key with
  | none => ok none
  | some key1 =>
    match o with
    | none => ok none
    | some expanded =>
      if made
      then ok (some { digest, key := key1, expanded, «public» := public1 })
      else ok none

/-- [chain_handshake::forms::{impl chain_handshake::steps::Identity for chain_handshake::forms::Stock}::verify]:
    Source: 'handshake/src/forms.rs' -/
def _root_.chain_handshake.forms.Stock.Insts.Chain_handshakeStepsIdentity.verify
  (self : forms.Stock) («name» : Slice Std.U8) («namespace» : Slice Std.U8)
  (message : Slice Std.U8) (signature : Slice Std.U8) :
  Result Bool
  := do
  if self.digest
  then
    forms.verify_named self.expanded.set «name» «namespace» message signature
  else
    let b ← mldsa.listed.filled self.expanded.set «name»
    if b
    then
      let s ← lift (Array.to_slice (Std.Array.empty Std.U8))
      let v ← forms.frame «namespace» message
      let s1 := alloc.vec.Vec.deref v
      mldsa.verify.verify self.expanded.set «name» s s1 signature
    else ok false

/-- [chain_handshake::steps::join]:
    Source: 'handshake/src/steps.rs' -/
def _root_.chain_handshake.steps.join
  (a : Slice Std.U8) (b : Slice Std.U8) : Result (alloc.vec.Vec Std.U8) := do
  let i := Slice.len a
  let i1 := Slice.len b
  let i2 ← i + i1
  let out := alloc.vec.Vec.with_capacity Std.U8 i2
  let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out a
  alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 b

/-- [chain_handshake::forms::{impl chain_handshake::steps::Identity for chain_handshake::forms::Stock}::sign]:
    Source: 'handshake/src/forms.rs' -/
def _root_.chain_handshake.forms.Stock.Insts.Chain_handshakeStepsIdentity.sign
  (self : forms.Stock) («namespace» : Slice Std.U8) (message : Slice Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let o ← forms.sign self.key self.expanded «namespace» message
  let signature ← core.option.Option.unwrap o
  if self.digest
  then
    let s := alloc.vec.Vec.deref self.public
    let s1 := alloc.vec.Vec.deref signature
    let carried ← steps.join s s1
    let _ ←
      alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes) signature
    ok carried
  else ok signature

/-- [chain_handshake::forms::{impl chain_handshake::steps::Identity for chain_handshake::forms::Stock}::signature_len]:
    Source: 'handshake/src/forms.rs' -/
def _root_.chain_handshake.forms.Stock.Insts.Chain_handshakeStepsIdentity.signature_len
  (self : forms.Stock) : Result Std.Usize := do
  if self.digest
  then
    let i ← mldsa.params.Set.pk_len self.expanded.set
    let i1 ← mldsa.params.Set.sig_len self.expanded.set
    i + i1
  else mldsa.params.Set.sig_len self.expanded.set

/-- [chain_handshake::forms::{impl chain_handshake::steps::Identity for chain_handshake::forms::Stock}::name]:
    Source: 'handshake/src/forms.rs' -/
def _root_.chain_handshake.forms.Stock.Insts.Chain_handshakeStepsIdentity.name
  (self : forms.Stock) : Result (alloc.vec.Vec Std.U8) := do
  if self.digest
  then
    let s := alloc.vec.Vec.deref self.public
    let a ← hash.name s
    let s1 ← lift (Array.to_slice a)
    alloc.slice.Slice.to_vec core.clone.CloneU8 s1
  else alloc.vec.CloneVec.clone core.clone.CloneU8 self.public

/-- Trait implementation: [chain_handshake::forms::{impl chain_handshake::steps::Identity for chain_handshake::forms::Stock}]
    Source: 'handshake/src/forms.rs' -/
@[reducible]
def _root_.chain_handshake.forms.Stock.Insts.Chain_handshakeStepsIdentity : steps.Identity forms.Stock
  := {
  «name» := forms.Stock.Insts.Chain_handshakeStepsIdentity.name
  signature_len := forms.Stock.Insts.Chain_handshakeStepsIdentity.signature_len
  sign := forms.Stock.Insts.Chain_handshakeStepsIdentity.sign
  verify := forms.Stock.Insts.Chain_handshakeStepsIdentity.verify
}

/-- [chain_handshake::hash::kmac]:
    Source: 'handshake/src/hash.rs' -/
def _root_.chain_handshake.hash.kmac
  (N : Std.Usize) (key : Slice Std.U8) (label : Slice Std.U8)
  (data : Slice Std.U8) :
  Result (Array Std.U8 N)
  := do
  let out := Array.repeat N 0#u8
  let x ← mldsa.keccak.Xof.kmac256 key label
  let x1 ← mldsa.keccak.Xof.with x data
  let s ← mldsa.keccak.Xof.finish_kmac_xof x1
  let (s1, to_slice_mut_back) ← lift (Array.to_slice_mut out)
  let (_, s2) ← mldsa.keccak.Stream.squeeze s s1
  ok (to_slice_mut_back s2)

/-- [chain_handshake::hash::keys]:
    Source: 'handshake/src/hash.rs' -/
def _root_.chain_handshake.hash.keys
  (shared : Array Std.U8 32#usize) (data : Slice Std.U8) :
  Result (Array Std.U8 96#usize)
  := do
  let s ← lift (Array.to_slice shared)
  let s1 ←
    lift (Array.to_slice
      (Array.make 13#usize [
        112#u8, 113#u8, 45#u8, 108#u8, 105#u8, 110#u8, 107#u8, 115#u8, 47#u8,
        107#u8, 101#u8, 121#u8, 115#u8
        ]))
  hash.kmac 96#usize s s1 data

/-- [chain_handshake::hash::dialer_seed]:
    Source: 'handshake/src/hash.rs' -/
def _root_.chain_handshake.hash.dialer_seed
  (entropy : Array Std.U8 32#usize) (data : Slice Std.U8) :
  Result (Array Std.U8 32#usize)
  := do
  let s ← lift (Array.to_slice entropy)
  let s1 ←
    lift (Array.to_slice
      (Array.make 20#usize [
        112#u8, 113#u8, 45#u8, 108#u8, 105#u8, 110#u8, 107#u8, 115#u8, 47#u8,
        100#u8, 105#u8, 97#u8, 108#u8, 101#u8, 114#u8, 45#u8, 115#u8, 101#u8,
        101#u8, 100#u8
        ]))
  hash.kmac 32#usize s s1 data

/-- [chain_handshake::hash::listener_coins]:
    Source: 'handshake/src/hash.rs' -/
def _root_.chain_handshake.hash.listener_coins
  (entropy : Array Std.U8 32#usize) (data : Slice Std.U8) :
  Result (Array Std.U8 130#usize)
  := do
  let s ← lift (Array.to_slice entropy)
  let s1 ←
    lift (Array.to_slice
      (Array.make 23#usize [
        112#u8, 113#u8, 45#u8, 108#u8, 105#u8, 110#u8, 107#u8, 115#u8, 47#u8,
        108#u8, 105#u8, 115#u8, 116#u8, 101#u8, 110#u8, 101#u8, 114#u8, 45#u8,
        99#u8, 111#u8, 105#u8, 110#u8, 115#u8
        ]))
  hash.kmac 130#usize s s1 data

/-- [chain_handshake::hash::hedge]:
    Source: 'handshake/src/hash.rs' -/
def _root_.chain_handshake.hash.hedge
  (signature : Slice Std.U8) : Result (Array Std.U8 32#usize) := do
  let s ←
    lift (Array.to_slice
      (Array.make 14#usize [
        112#u8, 113#u8, 45#u8, 108#u8, 105#u8, 110#u8, 107#u8, 115#u8, 47#u8,
        104#u8, 101#u8, 100#u8, 103#u8, 101#u8
        ]))
  let x ← mldsa.keccak.Xof.labelled s
  let x1 ← mldsa.keccak.Xof.with x signature
  mldsa.keccak.Xof.digest32 x1

/-- [chain_handshake::steps::KEY]
    Source: 'handshake/src/steps.rs' -/
@[global_simps, irreducible] def _root_.chain_handshake.steps.KEY : Std.Usize := 32#usize

/-- [chain_handshake::steps::SYN]
    Source: 'handshake/src/steps.rs' -/
@[global_simps, irreducible] def _root_.chain_handshake.steps.SYN : Result Std.Usize := composite.EK

/-- [chain_handshake::steps::LISTENER]
    Source: 'handshake/src/steps.rs' -/
@[global_simps, irreducible]
def _root_.chain_handshake.steps.LISTENER : Slice Std.U8 :=
  Array.to_slice
    (Array.make 17#usize [
      112#u8, 113#u8, 45#u8, 108#u8, 105#u8, 110#u8, 107#u8, 115#u8, 47#u8,
      108#u8, 105#u8, 115#u8, 116#u8, 101#u8, 110#u8, 101#u8, 114#u8
      ])

/-- [chain_handshake::steps::DIALER]
    Source: 'handshake/src/steps.rs' -/
@[global_simps, irreducible]
def _root_.chain_handshake.steps.DIALER : Slice Std.U8 :=
  Array.to_slice
    (Array.make 15#usize [
      112#u8, 113#u8, 45#u8, 108#u8, 105#u8, 110#u8, 107#u8, 115#u8, 47#u8,
      100#u8, 105#u8, 97#u8, 108#u8, 101#u8, 114#u8
      ])

/-- [chain_handshake::steps::{impl core::clone::Clone for chain_handshake::steps::Refusal}::clone]:
    Source: 'handshake/src/steps.rs' -/
def _root_.chain_handshake.steps.Refusal.Insts.CoreCloneClone.clone
  (self : steps.Refusal) : Result steps.Refusal := do
  ok self

/-- Trait implementation: [chain_handshake::steps::{impl core::clone::Clone for chain_handshake::steps::Refusal}]
    Source: 'handshake/src/steps.rs' -/
@[reducible]
def _root_.chain_handshake.steps.Refusal.Insts.CoreCloneClone : core.clone.Clone steps.Refusal := {
  clone := steps.Refusal.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [chain_handshake::steps::{impl core::marker::Copy for chain_handshake::steps::Refusal}]
    Source: 'handshake/src/steps.rs' -/
@[reducible]
def _root_.chain_handshake.steps.Refusal.Insts.CoreMarkerCopy : core.marker.Copy steps.Refusal := {
  cloneInst := steps.Refusal.Insts.CoreCloneClone
}

/-- [chain_handshake::steps::{impl core::fmt::Debug for chain_handshake::steps::Refusal}::fmt]:
    Source: 'handshake/src/steps.rs' -/
def _root_.chain_handshake.steps.Refusal.Insts.CoreFmtDebug.fmt
  (self : steps.Refusal) (f : core.fmt.Formatter) :
  Result ((core.result.Result Unit core.fmt.Error) × core.fmt.Formatter)
  := do
  match self with
  | steps.Refusal.Length => core.fmt.Formatter.write_str f (Rust.toStr "Length")
  | steps.Refusal.EncapsulationKey =>
    core.fmt.Formatter.write_str f (Rust.toStr "EncapsulationKey")
  | steps.Refusal.Signature =>
    core.fmt.Formatter.write_str f (Rust.toStr "Signature")
  | steps.Refusal.Ciphertext =>
    core.fmt.Formatter.write_str f (Rust.toStr "Ciphertext")
  | steps.Refusal.Confirmation =>
    core.fmt.Formatter.write_str f (Rust.toStr "Confirmation")

/-- Trait implementation: [chain_handshake::steps::{impl core::fmt::Debug for chain_handshake::steps::Refusal}]
    Source: 'handshake/src/steps.rs' -/
@[reducible]
def _root_.chain_handshake.steps.Refusal.Insts.CoreFmtDebug : core.fmt.Debug steps.Refusal := {
  fmt := steps.Refusal.Insts.CoreFmtDebug.fmt
}

/-- Trait implementation: [chain_handshake::steps::{impl core::marker::StructuralPartialEq for chain_handshake::steps::Refusal}]
    Source: 'handshake/src/steps.rs' -/
@[reducible]
def _root_.chain_handshake.steps.Refusal.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq steps.Refusal := {
}

/-- [chain_handshake::steps::{impl core::cmp::PartialEq<chain_handshake::steps::Refusal> for chain_handshake::steps::Refusal}::eq]:
    Source: 'handshake/src/steps.rs' -/
def _root_.chain_handshake.steps.Refusal.Insts.CoreCmpPartialEqRefusal.eq
  (self : steps.Refusal) (other : steps.Refusal) : Result Bool := do
  let self1 := read_discriminant self
  let other1 := read_discriminant other
  ok (self1 = other1)

/-- Trait implementation: [chain_handshake::steps::{impl core::cmp::PartialEq<chain_handshake::steps::Refusal> for chain_handshake::steps::Refusal}]
    Source: 'handshake/src/steps.rs' -/
@[reducible]
def _root_.chain_handshake.steps.Refusal.Insts.CoreCmpPartialEqRefusal : core.cmp.PartialEq
  steps.Refusal steps.Refusal := {
  eq := steps.Refusal.Insts.CoreCmpPartialEqRefusal.eq
}

/-- [chain_handshake::steps::{impl core::cmp::Eq for chain_handshake::steps::Refusal}::assert_fields_are_eq]:
    Source: 'handshake/src/steps.rs' -/
def _root_.chain_handshake.steps.Refusal.Insts.CoreCmpEq.assert_fields_are_eq
  (self : steps.Refusal) : Result Unit := do
  ok ()

/-- Trait implementation: [chain_handshake::steps::{impl core::cmp::Eq for chain_handshake::steps::Refusal}]
    Source: 'handshake/src/steps.rs' -/
@[reducible]
def _root_.chain_handshake.steps.Refusal.Insts.CoreCmpEq : core.cmp.Eq steps.Refusal := {
  partialEqInst := steps.Refusal.Insts.CoreCmpPartialEqRefusal
  assert_fields_are_eq := steps.Refusal.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [chain_handshake::steps::{impl core::ops::drop::Drop for chain_handshake::steps::SessionKey}::drop]:
    Source: 'handshake/src/steps.rs' -/
def _root_.chain_handshake.steps.SessionKey.Insts.CoreOpsDropDrop.drop
  (self : steps.SessionKey) : Result steps.SessionKey := do
  let a ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) self
  ok a

/-- [chain_handshake::steps::{chain_handshake::steps::SessionKey}::bytes]:
    Source: 'handshake/src/steps.rs' -/
def _root_.chain_handshake.steps.SessionKey.bytes
  (self : steps.SessionKey) : Result (Array Std.U8 32#usize) := do
  ok self

/-- Trait implementation: [chain_handshake::steps::{impl core::ops::drop::Drop for chain_handshake::steps::SessionKey}]
    Source: 'handshake/src/steps.rs' -/
@[reducible]
def _root_.chain_handshake.steps.SessionKey.Insts.CoreOpsDropDrop : core.ops.drop.Drop
  steps.SessionKey := {
  drop := steps.SessionKey.Insts.CoreOpsDropDrop.drop
}

/-- [chain_handshake::steps::syn_ack_len]:
    Source: 'handshake/src/steps.rs' -/
def _root_.chain_handshake.steps.syn_ack_len (signature_len : Std.Usize) : Result Std.Usize := do
  let i ← composite.CT
  let i1 ← i + signature_len
  i1 + steps.KEY

/-- [chain_handshake::steps::ack_len]:
    Source: 'handshake/src/steps.rs' -/
def _root_.chain_handshake.steps.ack_len (signature_len : Std.Usize) : Result Std.Usize := do
  signature_len + steps.KEY

/-- [chain_handshake::steps::body]:
    Source: 'handshake/src/steps.rs' -/
def _root_.chain_handshake.steps.body
  (listener : Slice Std.U8) (dialer : Slice Std.U8)
  (ek : Array Std.U8 1701#usize) (ct1 : Array Std.U8 1701#usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := Slice.len listener
  let i1 := Slice.len dialer
  let i2 ← i + i1
  let i3 ← composite.EK
  let i4 ← i2 + i3
  let i5 ← composite.CT
  let i6 ← i4 + i5
  let out := alloc.vec.Vec.with_capacity Std.U8 i6
  let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out listener
  let out2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 dialer
  let s ← lift (Array.to_slice ek)
  let out3 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out2 s
  let s1 ← lift (Array.to_slice ct1)
  alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out3 s1

/-- [chain_handshake::steps::keys]:
    Source: 'handshake/src/steps.rs' -/
def _root_.chain_handshake.steps.keys
  (shared : Array Std.U8 32#usize) («namespace» : Slice Std.U8)
  (body : Slice Std.U8) :
  Result steps.Keys
  := do
  let v ← steps.join body «namespace»
  let s := alloc.vec.Vec.deref v
  let out ← hash.keys shared s
  let s1 ← lift (Array.to_slice out)
  let a ← composite.part 32#usize s1 0#usize
  let s2 ← lift (Array.to_slice out)
  let a1 ← composite.part 32#usize s2 steps.KEY
  let s3 ← lift (Array.to_slice out)
  let i ← 2#usize * steps.KEY
  let a2 ← composite.part 32#usize s3 i
  let _ ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) out
  ok { confirm_listener := a, confirm_dialer := a1, session := a2 }

/-- [chain_handshake::steps::{impl core::ops::drop::Drop for chain_handshake::steps::Draw}::drop]:
    Source: 'handshake/src/steps.rs' -/
def _root_.chain_handshake.steps.Draw.Insts.CoreOpsDropDrop.drop
  (self : steps.Draw) : Result steps.Draw := do
  let a ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) self.entropy
  let a1 ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) self.hedge
  ok { self with entropy := a, hedge := a1 }

/-- Trait implementation: [chain_handshake::steps::{impl core::ops::drop::Drop for chain_handshake::steps::Draw}]
    Source: 'handshake/src/steps.rs' -/
@[reducible]
def _root_.chain_handshake.steps.Draw.Insts.CoreOpsDropDrop : core.ops.drop.Drop steps.Draw := {
  drop := steps.Draw.Insts.CoreOpsDropDrop.drop
}

/-- [chain_handshake::steps::draw_input]:
    Source: 'handshake/src/steps.rs' -/
def _root_.chain_handshake.steps.draw_input
  (draw : steps.Draw) (peer : Slice Std.U8) (syn : Slice Std.U8)
  («namespace» : Slice Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := Slice.len peer
  let i1 ← 40#usize + i
  let i2 := Slice.len syn
  let i3 ← i1 + i2
  let i4 := Slice.len «namespace»
  let i5 ← i3 + i4
  let input := alloc.vec.Vec.with_capacity Std.U8 i5
  let s ← lift (Array.to_slice draw.hedge)
  let input1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 input s
  let a ← lift (core.num.U64.to_be_bytes draw.time)
  let s1 ← lift (Array.to_slice a)
  let input2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 input1 s1
  let input3 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 input2 peer
  let input4 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 input3 syn
  alloc.vec.Vec.extend_from_slice core.clone.CloneU8 input4 «namespace»

/-- [chain_handshake::steps::{impl core::ops::drop::Drop for chain_handshake::steps::Listener}::drop]:
    Source: 'handshake/src/steps.rs' -/
def _root_.chain_handshake.steps.Listener.Insts.CoreOpsDropDrop.drop
  (self : steps.Listener) : Result steps.Listener := do
  let a ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) self.keys.confirm_dialer
  ok { self with keys := { self.keys with confirm_dialer := a } }

/-- [chain_handshake::steps::dial_start]:
    Source: 'handshake/src/steps.rs' -/
def _root_.chain_handshake.steps.dial_start
  («namespace» : Slice Std.U8) (listener : Slice Std.U8) (draw : steps.Draw) :
  Result (steps.Dialer × (alloc.vec.Vec Std.U8))
  := do
  let s ← lift (Array.to_slice (Std.Array.empty Std.U8))
  let input ← steps.draw_input draw listener s «namespace»
  let s1 := alloc.vec.Vec.deref input
  let seed ← hash.dialer_seed draw.entropy s1
  let (secret, ek) ← composite.generate seed
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) input
  let _ ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) seed
  let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 «namespace»
  let v1 ← alloc.slice.Slice.to_vec core.clone.CloneU8 listener
  let s2 ← lift (Array.to_slice ek)
  let v2 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s2
  ok ({ secret, ek, «namespace» := v, listener := v1 }, v2)

/-- [chain_handshake::steps::listen_start]:
    Source: 'handshake/src/steps.rs' -/
def _root_.chain_handshake.steps.listen_start
  {I : Type} (IdentityInst : steps.Identity I) (me : I)
  («namespace» : Slice Std.U8) (dialer : Slice Std.U8) (syn : Slice Std.U8)
  (draw : steps.Draw) :
  Result (core.result.Result (steps.Listener × (alloc.vec.Vec Std.U8))
    steps.Refusal)
  := do
  let «name» ← IdentityInst.«name» me
  let i := Slice.len syn
  let i1 ← steps.SYN
  if i != i1
  then ok (core.result.Result.Err steps.Refusal.Length)
  else
    let i2 := Slice.len dialer
    let i3 := alloc.vec.Vec.len «name»
    if i2 != i3
    then ok (core.result.Result.Err steps.Refusal.Length)
    else
      let ek ← composite.part 1701#usize syn 0#usize
      let input ← steps.draw_input draw dialer syn «namespace»
      let s := alloc.vec.Vec.deref input
      let coins ← hash.listener_coins draw.entropy s
      let encapsulated ← composite.encapsulate ek coins
      let _ ←
        alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes) input
      let _ ←
        Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes) coins
      match encapsulated with
      | none => ok (core.result.Result.Err steps.Refusal.EncapsulationKey)
      | some pair =>
        let (ct1, shared) := pair
        let s1 := alloc.vec.Vec.deref «name»
        let body ← steps.body s1 dialer ek ct1
        let s2 := alloc.vec.Vec.deref body
        let keys ← steps.keys shared «namespace» s2
        let _ ←
          Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
            U8.Insts.ZeroizeDefaultIsZeroes) shared
        let v ← steps.join «namespace» steps.LISTENER
        let s3 := alloc.vec.Vec.deref v
        let s4 := alloc.vec.Vec.deref body
        let signature ← IdentityInst.sign me s3 s4
        let i4 := alloc.vec.Vec.len signature
        let i5 ← steps.syn_ack_len i4
        let syn_ack := alloc.vec.Vec.with_capacity Std.U8 i5
        let s5 ← lift (Array.to_slice ct1)
        let syn_ack1 ←
          alloc.vec.Vec.extend_from_slice core.clone.CloneU8 syn_ack s5
        let s6 := alloc.vec.Vec.deref signature
        let syn_ack2 ←
          alloc.vec.Vec.extend_from_slice core.clone.CloneU8 syn_ack1 s6
        let s7 ← lift (Array.to_slice keys.confirm_listener)
        let syn_ack3 ←
          alloc.vec.Vec.extend_from_slice core.clone.CloneU8 syn_ack2 s7
        let v1 ← alloc.slice.Slice.to_vec core.clone.CloneU8 «namespace»
        let v2 ← alloc.slice.Slice.to_vec core.clone.CloneU8 dialer
        ok (core.result.Result.Ok
          ({ keys, body, «namespace» := v1, dialer := v2 }, syn_ack3))

/-- [chain_handshake::steps::dial_end]:
    Source: 'handshake/src/steps.rs' -/
def _root_.chain_handshake.steps.dial_end
  {I : Type} (IdentityInst : steps.Identity I) (me : I) (state : steps.Dialer)
  (syn_ack : Slice Std.U8) :
  Result (core.result.Result ((alloc.vec.Vec Std.U8) × steps.SessionKey)
    steps.Refusal)
  := do
  let «name» ← IdentityInst.«name» me
  let signature_len ← IdentityInst.signature_len me
  let i := Slice.len syn_ack
  let i1 ← steps.syn_ack_len signature_len
  if i != i1
  then ok (core.result.Result.Err steps.Refusal.Length)
  else
    let i2 := alloc.vec.Vec.len state.listener
    let i3 := alloc.vec.Vec.len «name»
    if i2 != i3
    then ok (core.result.Result.Err steps.Refusal.Length)
    else
      let ct1 ← composite.part 1701#usize syn_ack 0#usize
      let i4 ← composite.CT
      let i5 ← i4 + signature_len
      let i6 ← composite.CT
      let signature ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) syn_ack
          { start := i6, «end» := i5 }
      let i7 ← composite.CT
      let i8 ← i7 + signature_len
      let confirm ← composite.part 32#usize syn_ack i8
      let s := alloc.vec.Vec.deref state.listener
      let s1 := alloc.vec.Vec.deref «name»
      let body ← steps.body s s1 state.ek ct1
      let s2 := alloc.vec.Vec.deref state.namespace
      let signed_under ← steps.join s2 steps.LISTENER
      let s3 := alloc.vec.Vec.deref state.listener
      let s4 := alloc.vec.Vec.deref signed_under
      let s5 := alloc.vec.Vec.deref body
      let b ← IdentityInst.verify me s3 s4 s5 signature
      if b
      then
        let o ← composite.decapsulate state.secret ct1
        match o with
        | none => ok (core.result.Result.Err steps.Refusal.Ciphertext)
        | some shared =>
          let s6 := alloc.vec.Vec.deref state.namespace
          let s7 := alloc.vec.Vec.deref body
          let keys ← steps.keys shared s6 s7
          let _ ←
            Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
              U8.Insts.ZeroizeDefaultIsZeroes) shared
          let b1 ← ext.equal keys.confirm_listener confirm
          if b1
          then
            let s8 := alloc.vec.Vec.deref state.namespace
            let v ← steps.join s8 steps.DIALER
            let s9 := alloc.vec.Vec.deref v
            let s10 := alloc.vec.Vec.deref body
            let own ← IdentityInst.sign me s9 s10
            let s11 := alloc.vec.Vec.deref own
            let s12 ← lift (Array.to_slice keys.confirm_dialer)
            let v1 ← steps.join s11 s12
            ok (core.result.Result.Ok (v1, keys.session))
          else ok (core.result.Result.Err steps.Refusal.Confirmation)
      else ok (core.result.Result.Err steps.Refusal.Signature)

/-- [chain_handshake::steps::listen_end]:
    Source: 'handshake/src/steps.rs' -/
def _root_.chain_handshake.steps.listen_end
  {I : Type} (IdentityInst : steps.Identity I) (me : I)
  (state : steps.Listener) (ack : Slice Std.U8) :
  Result (core.result.Result steps.SessionKey steps.Refusal)
  := do
  let signature_len ← IdentityInst.signature_len me
  let i := Slice.len ack
  let i1 ← steps.ack_len signature_len
  if i != i1
  then ok (core.result.Result.Err steps.Refusal.Length)
  else
    let confirm ← composite.part 32#usize ack signature_len
    let s := alloc.vec.Vec.deref state.namespace
    let signed_under ← steps.join s steps.DIALER
    let s1 := alloc.vec.Vec.deref state.dialer
    let s2 := alloc.vec.Vec.deref signed_under
    let s3 := alloc.vec.Vec.deref state.body
    let s4 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) ack
        { «end» := signature_len }
    let b ← IdentityInst.verify me s1 s2 s3 s4
    if b
    then
      let b1 ← ext.equal state.keys.confirm_dialer confirm
      if b1
      then ok (core.result.Result.Ok state.keys.session)
      else ok (core.result.Result.Err steps.Refusal.Confirmation)
    else ok (core.result.Result.Err steps.Refusal.Signature)

/-- Trait implementation: [chain_handshake::steps::{impl core::ops::drop::Drop for chain_handshake::steps::Listener}]
    Source: 'handshake/src/steps.rs' -/
@[reducible]
def _root_.chain_handshake.steps.Listener.Insts.CoreOpsDropDrop : core.ops.drop.Drop steps.Listener
  := {
  drop := steps.Listener.Insts.CoreOpsDropDrop.drop
}

end chain_handshake
