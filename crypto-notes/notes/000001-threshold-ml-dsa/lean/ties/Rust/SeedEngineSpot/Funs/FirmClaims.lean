-- Written by code/translate.sh from the crate seed-engine. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.SeedEngineSpot.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace seed_engine

variable [X : seed_engine.Ext]

/-- [seed_engine::firm::claims::message]:
    Source: 'seed-engine/src/firm/claims.rs' -/
def _root_.seed_engine.firm.claims.message
  (kid : Array Std.U8 64#usize) (tag : firm.claims.Tag) (signer : Std.Usize)
  (on : Array Std.U8 64#usize) (values : Slice Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := Slice.len values
  let i1 ← 130#usize + i
  let out := alloc.vec.Vec.with_capacity Std.U8 i1
  let s ← lift (Array.to_slice kid)
  let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
  let tag1 := read_discriminant tag
  let i2 ← lift (IScalar.hcast .U8 tag1)
  let i3 ← lift (UScalar.cast .U8 signer)
  let s1 ← lift (Array.to_slice (Array.make 2#usize [ i2, i3 ]))
  let out2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 s1
  let s2 ← lift (Array.to_slice on)
  let out3 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out2 s2
  alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out3 values

/-- [seed_engine::firm::claims::SIGNATURE_BYTES]
    Source: 'seed-engine/src/firm/claims.rs' -/
@[global_simps, irreducible]
def _root_.seed_engine.firm.claims.SIGNATURE_BYTES : Std.Usize := 4627#usize

/-- [seed_engine::firm::claims::{seed_engine::firm::claims::Signer}::sign]: loop body 0:
    Source: 'seed-engine/src/firm/claims.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.claims.Signer.sign_loop.body
  (sk : mldsa.sign.SigningKey) (v : alloc.vec.Vec Std.U8)
  (z : zeroize.Zeroizing (Array Std.U8 32#usize))
  (z1 : zeroize.Zeroizing (Array Std.U8 32#usize))
  (bytes : alloc.vec.Vec Std.U8) (i : Std.U64) (out : alloc.vec.Vec Std.U8)
  (done1 : Bool) :
  Result (ControlFlow (Std.U64 × (alloc.vec.Vec Std.U8) × Bool) (Std.U64 ×
    (alloc.vec.Vec Std.U8)))
  := do
  if done1
  then ok (done (i, out))
  else
    let i1 ← i + 1#u64
    let number ← lift (core.num.U64.to_le_bytes i1)
    let a ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) z
    let a1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) z1
    let s ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a1 ()
    let s1 ← lift (Array.to_slice number)
    let s2 ← lift (Array.to_slice (Array.make 2#usize [ s, s1 ]))
    let hedge ← hash.short a (Rust.toStr "seed-engine/firm-hedge") s2
    let s3 := alloc.vec.Vec.deref v
    let s4 := alloc.vec.Vec.deref bytes
    let (s5, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut out)
    let (done2, s6) ← mldsa.sign.SigningKey.sign sk s3 s4 hedge s5
    let out1 := deref_mut_back s6
    ok (cont (i1, out1, done2))

/-- [seed_engine::firm::claims::{seed_engine::firm::claims::Signer}::sign]: loop 0:
    Source: 'seed-engine/src/firm/claims.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.claims.Signer.sign_loop
  (sk : mldsa.sign.SigningKey) (v : alloc.vec.Vec Std.U8)
  (z : zeroize.Zeroizing (Array Std.U8 32#usize))
  (z1 : zeroize.Zeroizing (Array Std.U8 32#usize)) (i : Std.U64)
  (bytes : alloc.vec.Vec Std.U8) (out : alloc.vec.Vec Std.U8) (done1 : Bool) :
  Result (Std.U64 × (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (i1, out1, done2) => firm.claims.Signer.sign_loop.body sk v z z1 bytes
      i1 out1 done2)
    (i, out, done1)

/-- [seed_engine::firm::claims::{seed_engine::firm::claims::Signer}::sign]:
    Source: 'seed-engine/src/firm/claims.rs' -/
def _root_.seed_engine.firm.claims.Signer.sign
  (self : firm.claims.Signer) (kid : Array Std.U8 64#usize)
  (tag : firm.claims.Tag) (on : Array Std.U8 64#usize) (values : Slice Std.U8)
  :
  Result ((alloc.vec.Vec Std.U8) × firm.claims.Signer)
  := do
  let bytes ← firm.claims.message kid tag self.me on values
  let out ←
    alloc.vec.from_elem core.clone.CloneU8 0#u8 firm.claims.SIGNATURE_BYTES
  let (i, out1) ←
    firm.claims.Signer.sign_loop self.key self.context self.coins self.more
      self.used bytes out false
  ok (out1, { self with used := i })

/-- [seed_engine::firm::claims::{seed_engine::firm::claims::Roster}::holds]:
    Source: 'seed-engine/src/firm/claims.rs' -/
def _root_.seed_engine.firm.claims.Roster.holds
  (self : firm.claims.Roster) (tag : firm.claims.Tag) (signer : Std.Usize)
  (on : Array Std.U8 64#usize) (values : Slice Std.U8)
  (signature : Slice Std.U8) :
  Result Bool
  := do
  let bytes ← firm.claims.message self.kid tag signer on values
  let i := alloc.vec.Vec.len self.keys
  if signer < i
  then
    let pk ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        mldsa.verify.PublicKey) self.keys signer
    let s := alloc.vec.Vec.deref self.context
    let s1 := alloc.vec.Vec.deref bytes
    mldsa.verify.PublicKey.verify pk s s1 signature
  else ok false

/-- [seed_engine::firm::claims::{seed_engine::firm::claims::Roster}::kid]:
    Source: 'seed-engine/src/firm/claims.rs' -/
def _root_.seed_engine.firm.claims.Roster.impl.kid
  (self : firm.claims.Roster) : Result (Array Std.U8 64#usize) := do
  ok self.kid

/-- [seed_engine::firm::claims::KEY_BYTES]
    Source: 'seed-engine/src/firm/claims.rs' -/
@[global_simps, irreducible]
def _root_.seed_engine.firm.claims.KEY_BYTES : Std.Usize := 2592#usize

/-- [seed_engine::firm::claims::CONTEXT]
    Source: 'seed-engine/src/firm/claims.rs' -/
@[global_simps, irreducible]
def _root_.seed_engine.firm.claims.CONTEXT : Slice Std.U8 :=
  Array.to_slice
    (Array.make 22#usize [
      115#u8, 101#u8, 101#u8, 100#u8, 45#u8, 101#u8, 110#u8, 103#u8, 105#u8,
      110#u8, 101#u8, 47#u8, 102#u8, 105#u8, 114#u8, 109#u8, 45#u8, 99#u8,
      108#u8, 97#u8, 105#u8, 109#u8
      ])

/-- [seed_engine::firm::claims::{impl core::clone::Clone for seed_engine::firm::claims::Tag}::clone]:
    Source: 'seed-engine/src/firm/claims.rs' -/
def _root_.seed_engine.firm.claims.Tag.Insts.CoreCloneClone.clone
  (self : firm.claims.Tag) : Result firm.claims.Tag := do
  ok self

/-- Trait implementation: [seed_engine::firm::claims::{impl core::clone::Clone for seed_engine::firm::claims::Tag}]
    Source: 'seed-engine/src/firm/claims.rs' -/
@[reducible]
def _root_.seed_engine.firm.claims.Tag.Insts.CoreCloneClone : core.clone.Clone firm.claims.Tag
  := {
  clone := firm.claims.Tag.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [seed_engine::firm::claims::{impl core::marker::Copy for seed_engine::firm::claims::Tag}]
    Source: 'seed-engine/src/firm/claims.rs' -/
@[reducible]
def _root_.seed_engine.firm.claims.Tag.Insts.CoreMarkerCopy : core.marker.Copy firm.claims.Tag
  := {
  cloneInst := firm.claims.Tag.Insts.CoreCloneClone
}

/-- Trait implementation: [seed_engine::firm::claims::{impl core::marker::StructuralPartialEq for seed_engine::firm::claims::Tag}]
    Source: 'seed-engine/src/firm/claims.rs' -/
@[reducible]
def _root_.seed_engine.firm.claims.Tag.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq firm.claims.Tag := {
}

/-- [seed_engine::firm::claims::{impl core::cmp::PartialEq<seed_engine::firm::claims::Tag> for seed_engine::firm::claims::Tag}::eq]:
    Source: 'seed-engine/src/firm/claims.rs' -/
def _root_.seed_engine.firm.claims.Tag.Insts.CoreCmpPartialEqTag.eq
  (self : firm.claims.Tag) (other : firm.claims.Tag) : Result Bool := do
  let self1 := read_discriminant self
  let other1 := read_discriminant other
  ok (self1 = other1)

/-- Trait implementation: [seed_engine::firm::claims::{impl core::cmp::PartialEq<seed_engine::firm::claims::Tag> for seed_engine::firm::claims::Tag}]
    Source: 'seed-engine/src/firm/claims.rs' -/
@[reducible]
impl_def firm.claims.Tag.Insts.CoreCmpPartialEqTag : core.cmp.PartialEq
  firm.claims.Tag firm.claims.Tag := {
  eq := firm.claims.Tag.Insts.CoreCmpPartialEqTag.eq
  ne := core.cmp.PartialEq.ne.trait_default
    firm.claims.Tag.Insts.CoreCmpPartialEqTag
}

/-- [seed_engine::firm::claims::{impl core::cmp::Eq for seed_engine::firm::claims::Tag}::assert_fields_are_eq]:
    Source: 'seed-engine/src/firm/claims.rs' -/
def _root_.seed_engine.firm.claims.Tag.Insts.CoreCmpEq.assert_fields_are_eq
  (self : firm.claims.Tag) : Result Unit := do
  ok ()

/-- Trait implementation: [seed_engine::firm::claims::{impl core::cmp::Eq for seed_engine::firm::claims::Tag}]
    Source: 'seed-engine/src/firm/claims.rs' -/
@[reducible]
def _root_.seed_engine.firm.claims.Tag.Insts.CoreCmpEq : core.cmp.Eq firm.claims.Tag := {
  partialEqInst := firm.claims.Tag.Insts.CoreCmpPartialEqTag
  assert_fields_are_eq := firm.claims.Tag.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [seed_engine::firm::claims::expand]:
    Source: 'seed-engine/src/firm/claims.rs' -/
def _root_.seed_engine.firm.claims.expand
  (keys1 : Slice (alloc.vec.Vec Std.U8)) (i : Std.Usize) :
  Result (Option mldsa.verify.PublicKey)
  := do
  let s ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      (alloc.vec.Vec Std.U8)) keys1 { «end» := i }
  let v ← Slice.index_usize keys1 i
  let b ←
    core.slice.Slice.contains (core.cmp.PartialEqVec core.cmp.PartialEqU8) s v
  if b
  then ok none
  else
    let v1 ← Slice.index_usize keys1 i
    let s1 := alloc.vec.Vec.deref v1
    let b1 ← mldsa.listed.filled mldsa.params.Set.MlDsa87 s1
    if b1
    then
      let v2 ← Slice.index_usize keys1 i
      let s2 := alloc.vec.Vec.deref v2
      let o ← mldsa.verify.PublicKey.expand mldsa.params.Set.MlDsa87 s2
      let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val => ok (some val)
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
          mldsa.verify.PublicKey residual
    else ok none

/-- [seed_engine::firm::claims::expanded]: loop body 0:
    Source: 'seed-engine/src/firm/claims.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.claims.expanded_loop.body
  (keys1 : Slice (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec mldsa.verify.PublicKey) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    mldsa.verify.PublicKey)) (Option (alloc.vec.Vec mldsa.verify.PublicKey)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (some out))
  | some i =>
    let o1 ← firm.claims.expand keys1 i
    let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o1
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let out1 ← alloc.vec.Vec.push out val
      ok (cont (iter1, out1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let o2 ←
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
          (alloc.vec.Vec mldsa.verify.PublicKey) residual
      ok (done o2)

/-- [seed_engine::firm::claims::expanded]: loop 0:
    Source: 'seed-engine/src/firm/claims.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.claims.expanded_loop
  (iter : core.ops.range.Range Std.Usize)
  (keys1 : Slice (alloc.vec.Vec Std.U8))
  (out : alloc.vec.Vec mldsa.verify.PublicKey) :
  Result (Option (alloc.vec.Vec mldsa.verify.PublicKey))
  := do
  loop
    (fun (iter1, out1) => firm.claims.expanded_loop.body keys1 iter1 out1)
    (iter, out)

/-- [seed_engine::firm::claims::expanded]:
    Source: 'seed-engine/src/firm/claims.rs' -/
def _root_.seed_engine.firm.claims.expanded
  (keys1 : Slice (alloc.vec.Vec Std.U8)) :
  Result (Option (alloc.vec.Vec mldsa.verify.PublicKey))
  := do
  let i := Slice.len keys1
  let out := alloc.vec.Vec.with_capacity mldsa.verify.PublicKey i
  let i1 := Slice.len keys1
  firm.claims.expanded_loop { start := 0#usize, «end» := i1 } keys1 out

/-- [seed_engine::firm::claims::{seed_engine::firm::claims::Roster}::new]:
    Source: 'seed-engine/src/firm/claims.rs' -/
def _root_.seed_engine.firm.claims.Roster.new
  (kid : Array Std.U8 64#usize) (keys1 : Slice (alloc.vec.Vec Std.U8)) :
  Result (Option firm.claims.Roster)
  := do
  let o ← firm.claims.expanded keys1
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 firm.claims.CONTEXT
    ok (some { kid, keys := val, context := v })
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      firm.claims.Roster residual

/-- [seed_engine::firm::claims::{seed_engine::firm::claims::Roster}::under]:
    Source: 'seed-engine/src/firm/claims.rs' -/
def _root_.seed_engine.firm.claims.Roster.under
  (self : firm.claims.Roster) (context : Slice Std.U8) :
  Result firm.claims.Roster
  := do
  let i := Slice.len context
  massert (i < 256#usize)
  let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 context
  ok { self with context := v }

/-- [seed_engine::firm::claims::{seed_engine::firm::claims::Signer}::new]:
    Source: 'seed-engine/src/firm/claims.rs' -/
def _root_.seed_engine.firm.claims.Signer.new
  (seed : Array Std.U8 32#usize) (me : Std.Usize)
  (fresh : Array Std.U8 64#usize) :
  Result (Option (firm.claims.Signer × (alloc.vec.Vec Std.U8)))
  := do
  let s ← lift (Array.to_slice fresh)
  let b ← keys.blank s
  if b
  then ok none
  else
    let «public» ←
      alloc.vec.from_elem core.clone.CloneU8 0#u8 firm.claims.KEY_BYTES
    let i ← mldsa.params.Set.sk_len mldsa.params.Set.MlDsa87
    let v ← alloc.vec.from_elem core.clone.CloneU8 0#u8 i
    let secret ←
      zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v
    let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut «public»)
    let (v1, deref_mut_back1) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) secret
    let (s2, deref_mut_back2) ← lift (alloc.vec.Vec.deref_mut v1)
    let (b1, s3, s4) ← mldsa.sign.keygen mldsa.params.Set.MlDsa87 seed s1 s2
    if b1
    then
      let v2 := deref_mut_back2 s4
      let secret1 := deref_mut_back1 v2
      let v3 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes)) secret1
      let s5 := alloc.vec.Vec.deref v3
      let o ← mldsa.sign.SigningKey.expand mldsa.params.Set.MlDsa87 s5
      let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let a := Array.repeat 32#usize 0#u8
        let z ←
          zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 32#usize
            (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a
        let a1 := Array.repeat 32#usize 0#u8
        let z1 ←
          zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 32#usize
            (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a1
        let s6 ← lift (Array.to_slice seed)
        let s7 ← lift (Array.to_slice fresh)
        let s8 ← lift (Array.to_slice (Array.make 2#usize [ s6, s7 ]))
        let stream ← hash.oracle (Rust.toStr "seed-engine/firm-own") s8
        let (a2, deref_mut_back3) ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
            (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
            U8.Insts.ZeroizeDefaultIsZeroes)) z
        let (s9, index_mut_back) ←
          core.array.Array.index_mut (core.ops.index.IndexMutSlice
            (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a2 ()
        let (stream1, s10) ← mldsa.keccak.Stream.squeeze stream s9
        let (a3, deref_mut_back4) ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
            (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
            U8.Insts.ZeroizeDefaultIsZeroes)) z1
        let (s11, index_mut_back1) ←
          core.array.Array.index_mut (core.ops.index.IndexMutSlice
            (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a3 ()
        let (_, s12) ← mldsa.keccak.Stream.squeeze stream1 s11
        let v4 ←
          alloc.slice.Slice.to_vec core.clone.CloneU8 firm.claims.CONTEXT
        let a4 := index_mut_back s10
        let coins := deref_mut_back3 a4
        let a5 := index_mut_back1 s12
        let more := deref_mut_back4 a5
        let public1 := deref_mut_back s3
        ok (some
          ({ me, key := val, context := v4, coins, more, used := 0#u64 },
          public1))
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
          (firm.claims.Signer × (alloc.vec.Vec Std.U8)) residual
    else ok none

/-- [seed_engine::firm::claims::{seed_engine::firm::claims::Signer}::under]:
    Source: 'seed-engine/src/firm/claims.rs' -/
def _root_.seed_engine.firm.claims.Signer.under
  (self : firm.claims.Signer) (context : Slice Std.U8) :
  Result firm.claims.Signer
  := do
  let i := Slice.len context
  massert (i < 256#usize)
  let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 context
  ok { self with context := v }

/-- [seed_engine::firm::claims::{seed_engine::firm::claims::Signer}::draw]:
    Source: 'seed-engine/src/firm/claims.rs' -/
def _root_.seed_engine.firm.claims.Signer.draw
  (self : firm.claims.Signer) (number : Std.U64) :
  Result (Array Std.U8 64#usize)
  := do
  let out := Array.repeat 64#usize 0#u8
  let a ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (Array.Insts.ZeroizeZeroize
      32#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
      self.coins
  let a1 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (Array.Insts.ZeroizeZeroize
      32#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
      self.more
  let s ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a1 ()
  let a2 ← lift (core.num.U64.to_le_bytes number)
  let s1 ← lift (Array.to_slice a2)
  let s2 ← lift (Array.to_slice (Array.make 2#usize [ s, s1 ]))
  let s3 ← hash.prf a (Rust.toStr "seed-engine/firm-draw") s2
  let (s4, to_slice_mut_back) ← lift (Array.to_slice_mut out)
  let (_, s5) ← mldsa.keccak.Stream.squeeze s3 s4
  ok (to_slice_mut_back s5)

/-- [seed_engine::firm::claims::{seed_engine::firm::claims::Signer}::coins]:
    Source: 'seed-engine/src/firm/claims.rs' -/
def _root_.seed_engine.firm.claims.Signer.impl.coins
  (self : firm.claims.Signer) :
  Result ((Array Std.U8 64#usize) × firm.claims.Signer)
  := do
  let i ← self.used + 1#u64
  let a ← firm.claims.Signer.draw { self with used := i } i
  ok (a, { self with used := i })

/-- [seed_engine::firm::claims::{seed_engine::firm::claims::Signer}::lasting]:
    Source: 'seed-engine/src/firm/claims.rs' -/
def _root_.seed_engine.firm.claims.Signer.lasting
  (self : firm.claims.Signer) : Result (Array Std.U8 64#usize) := do
  firm.claims.Signer.draw self 0#u64

end seed_engine
