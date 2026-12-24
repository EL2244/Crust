-- Written by code/translate.sh from the crate gyre-helped. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GyreHelped.Types
import Rust.GyreHelped.Ext
import Rust.GyreHelped.Funs.CoreSrcSliceCmp
import Rust.GyreHelped.Funs.Extension
import Rust.GyreHelped.Funs.HandOff
import Rust.GyreHelped.Funs.Hash
import Rust.GyreHelped.Funs.Key
import Rust.GyreHelped.Funs.Pack
import Rust.GyreHelped.Funs.PublicTest
import Rust.GyreHelped.Funs.Wire
import Rust.GyreHelped.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace gyre_helped

variable [X : Ext]

/-- [gyre_helped::sign::put_name]:
    Source: 'gyre-helped/src/sign.rs' -/
def _root_.gyre_helped.sign.put_name
  (w : wire.Writer) (label : Array Std.U8 64#usize) (group : Std.U32)
  (lane : Std.U32) :
  Result wire.Writer
  := do
  let s ← lift (Array.to_slice label)
  let w1 ← wire.Writer.bytes w s
  let i ← lift (UScalar.cast .Usize group)
  let w2 ← wire.Writer.number w1 i
  let i1 ← lift (UScalar.cast .Usize lane)
  wire.Writer.number w2 i1

/-- [gyre_helped::sign::request_one]:
    Source: 'gyre-helped/src/sign.rs' -/
def _root_.gyre_helped.sign.request_one
  (label : Array Std.U8 64#usize) (group : Std.U32) (lane : Std.U32)
  (formatted : Slice Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let w ← wire.Writer.new
  let w1 ← sign.put_name w label group lane
  let i := Slice.len formatted
  let w2 ← wire.Writer.number w1 i
  let w3 ← wire.Writer.bytes w2 formatted
  wire.Writer.finish w3

/-- [gyre_helped::sign::first_link]:
    Source: 'gyre-helped/src/sign.rs' -/
def _root_.gyre_helped.sign.first_link
  (label : Array Std.U8 64#usize) (group : Std.U32) (lane : Std.U32)
  (formatted : Slice Std.U8) :
  Result (Array Std.U8 64#usize)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 19#usize [
        103#u8, 121#u8, 114#u8, 101#u8, 45#u8, 104#u8, 101#u8, 108#u8, 112#u8,
        101#u8, 100#u8, 47#u8, 97#u8, 116#u8, 116#u8, 101#u8, 109#u8, 112#u8,
        116#u8
        ]))
  let s1 ← lift (Array.to_slice label)
  let a ← lift (core.num.U32.to_le_bytes group)
  let s2 ← lift (Array.to_slice a)
  let a1 ← lift (core.num.U32.to_le_bytes lane)
  let s3 ← lift (Array.to_slice a1)
  let s4 ← lift (Array.to_slice (Array.make 4#usize [ s1, s2, s3, formatted ]))
  hash.digest s s4

/-- [gyre_helped::sign::AT_E]
    Source: 'gyre-helped/src/sign.rs' -/
@[global_simps, irreducible]
def _root_.gyre_helped.sign.AT_E : Result Std.Usize := key.N1 + key.N2

/-- [gyre_helped::sign::w1_polys]: loop body 0:
    Source: 'gyre-helped/src/sign.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.sign.w1_polys_loop.body
  (w1 : Slice Std.U32) (iter : core.ops.range.Range Std.Usize)
  (out : Array (Array Std.U32 256#usize) 6#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U32
    256#usize) 6#usize)) (Array (Array Std.U32 256#usize) 6#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    let i ← Slice.index_usize w1 c
    let i1 ← c / 256#usize
    let i2 ← c % 256#usize
    let (a, index_mut_back) ← Array.index_mut_usize out i1
    let a1 ← Array.update a i2 i
    let a2 := index_mut_back a1
    ok (cont (iter1, a2))

/-- [gyre_helped::sign::w1_polys]: loop 0:
    Source: 'gyre-helped/src/sign.rs' -/
@[rust_loop]
def _root_.gyre_helped.sign.w1_polys_loop
  (iter : core.ops.range.Range Std.Usize) (w1 : Slice Std.U32)
  (out : Array (Array Std.U32 256#usize) 6#usize) :
  Result (Array (Array Std.U32 256#usize) 6#usize)
  := do
  loop
    (fun (iter1, out1) => sign.w1_polys_loop.body w1 iter1 out1)
    (iter, out)

/-- [gyre_helped::sign::w1_polys]:
    Source: 'gyre-helped/src/sign.rs' -/
def _root_.gyre_helped.sign.w1_polys
  (w1 : Slice Std.U32) : Result (Array (Array Std.U32 256#usize) 6#usize) := do
  let a := Array.repeat 256#usize 0#u32
  let out := Array.repeat 6#usize a
  sign.w1_polys_loop { start := 0#usize, «end» := key.N2 } w1 out

/-- [gyre_helped::sign::challenge]:
    Source: 'gyre-helped/src/sign.rs' -/
def _root_.gyre_helped.sign.challenge
  (mu : Array Std.U8 64#usize) (w1 : Slice Std.U32) :
  Result ((Array Std.U8 64#usize) × (Array Std.U32 256#usize))
  := do
  let a ← sign.w1_polys w1
  let s ← lift (Array.to_slice a)
  let c_tilde ← mldsa.hash.commitment_hash key.SET mu s
  let s1 ← lift (Array.to_slice c_tilde)
  let c_hat ← mldsa.sample.challenge key.SET s1
  let c_hat1 ← mldsa.ring.ntt c_hat
  ok (c_tilde, c_hat1)

/-- [gyre_helped::sign::digits_of]: loop body 0:
    Source: 'gyre-helped/src/sign.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.sign.digits_of_loop.body
  (e : Slice Std.U32) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    let i ← c / 5#usize
    let i1 := Slice.len e
    let x ←
      if i < i1
      then do
           let i2 ← c / 5#usize
           Slice.index_usize e i2
      else ok 0#u32
    let i2 ← c % 5#usize
    let i3 ← 4#usize * i2
    let i4 ← x >>> i3
    let i5 ← i4 % 16#u32
    let out1 ← alloc.vec.Vec.push out i5
    ok (cont (iter1, out1))

/-- [gyre_helped::sign::digits_of]: loop 0:
    Source: 'gyre-helped/src/sign.rs' -/
@[rust_loop]
def _root_.gyre_helped.sign.digits_of_loop
  (iter : core.ops.range.Range Std.Usize) (e : Slice Std.U32)
  (out : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1) => sign.digits_of_loop.body e iter1 out1)
    (iter, out)

/-- [gyre_helped::sign::digits_of]:
    Source: 'gyre-helped/src/sign.rs' -/
def _root_.gyre_helped.sign.digits_of (e : Slice Std.U32) : Result (alloc.vec.Vec Std.U32) := do
  let out := alloc.vec.Vec.with_capacity Std.U32 key.N2
  sign.digits_of_loop { start := 0#usize, «end» := key.N2 } e out

/-- [gyre_helped::sign::request_two]:
    Source: 'gyre-helped/src/sign.rs' -/
def _root_.gyre_helped.sign.request_two
  (label : Array Std.U8 64#usize) (group : Std.U32) (lane : Std.U32)
  (e : Slice Std.U32) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let w ← wire.Writer.new
  let w1 ← sign.put_name w label group lane
  let w2 ← wire.Writer.values w1 e
  wire.Writer.finish w2

/-- [gyre_helped::sign::next_link]:
    Source: 'gyre-helped/src/sign.rs' -/
def _root_.gyre_helped.sign.next_link
  (chain : Array Std.U8 64#usize) (reply : Slice Std.U32) :
  Result (Array Std.U8 64#usize)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 17#usize [
        103#u8, 121#u8, 114#u8, 101#u8, 45#u8, 104#u8, 101#u8, 108#u8, 112#u8,
        101#u8, 100#u8, 47#u8, 114#u8, 101#u8, 112#u8, 108#u8, 121#u8
        ]))
  let s1 ← lift (Array.to_slice chain)
  let v ← hash.bytes_of reply
  let s2 := alloc.vec.Vec.deref v
  let s3 ← lift (Array.to_slice (Array.make 2#usize [ s1, s2 ]))
  hash.digest s s3

/-- [gyre_helped::sign::AT_X]
    Source: 'gyre-helped/src/sign.rs' -/
@[global_simps, irreducible] def _root_.gyre_helped.sign.AT_X : Std.Usize := key.N1

/-- [gyre_helped::sign::AT_XI]
    Source: 'gyre-helped/src/sign.rs' -/
@[global_simps, irreducible] def _root_.gyre_helped.sign.AT_XI : Std.Usize := 0#usize

/-- [gyre_helped::sign::request_three]:
    Source: 'gyre-helped/src/sign.rs' -/
def _root_.gyre_helped.sign.request_three
  (label : Array Std.U8 64#usize) (group : Std.U32) (lane : Std.U32)
  (psi : Slice Std.U32) (psi2 : Slice Std.U32) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let w ← wire.Writer.new
  let w1 ← sign.put_name w label group lane
  let w2 ← wire.Writer.values w1 psi
  let w3 ← wire.Writer.values w2 psi2
  wire.Writer.finish w3

/-- [gyre_helped::sign::AT_TAGS]
    Source: 'gyre-helped/src/sign.rs' -/
@[global_simps, irreducible] def _root_.gyre_helped.sign.AT_TAGS : Result Std.Usize := key.OUTPUTS

/-- [gyre_helped::sign::AT_M]
    Source: 'gyre-helped/src/sign.rs' -/
@[global_simps, irreducible]
def _root_.gyre_helped.sign.AT_M : Result Std.Usize := do let i ← key.N1 + key.N2
                                                          i + key.E_VALUES

/-- [gyre_helped::sign::unlocking]:
    Source: 'gyre-helped/src/sign.rs' -/
def _root_.gyre_helped.sign.unlocking
  (chain : Array Std.U8 64#usize) (signer : Std.U32)
  (g : extension.Ext 11#usize) :
  Result (alloc.vec.Vec Std.U32)
  := do
  let s ← lift (Array.to_slice g)
  let seed ← hash.bytes_of s
  let s1 ←
    lift (Array.to_slice
      (Array.make 16#usize [
        103#u8, 121#u8, 114#u8, 101#u8, 45#u8, 104#u8, 101#u8, 108#u8, 112#u8,
        101#u8, 100#u8, 47#u8, 108#u8, 111#u8, 99#u8, 107#u8
        ]))
  let s2 ← lift (Array.to_slice chain)
  let a ← lift (core.num.U32.to_le_bytes signer)
  let s3 ← lift (Array.to_slice a)
  let s4 := alloc.vec.Vec.deref seed
  let s5 ← lift (Array.to_slice (Array.make 3#usize [ s2, s3, s4 ]))
  let out ← hash.values s1 s5 key.M_VALUES
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) seed
  ok out

/-- [gyre_helped::sign::{impl core::clone::Clone for gyre_helped::sign::Stage}::clone]:
    Source: 'gyre-helped/src/sign.rs' -/
def _root_.gyre_helped.sign.Stage.Insts.CoreCloneClone.clone
  (self : sign.Stage) : Result sign.Stage := do
  ok self

/-- Trait implementation: [gyre_helped::sign::{impl core::clone::Clone for gyre_helped::sign::Stage}]
    Source: 'gyre-helped/src/sign.rs' -/
@[reducible]
def _root_.gyre_helped.sign.Stage.Insts.CoreCloneClone : core.clone.Clone sign.Stage := {
  clone := sign.Stage.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [gyre_helped::sign::{impl core::marker::Copy for gyre_helped::sign::Stage}]
    Source: 'gyre-helped/src/sign.rs' -/
@[reducible]
def _root_.gyre_helped.sign.Stage.Insts.CoreMarkerCopy : core.marker.Copy sign.Stage := {
  cloneInst := sign.Stage.Insts.CoreCloneClone
}

/-- Trait implementation: [gyre_helped::sign::{impl core::marker::StructuralPartialEq for gyre_helped::sign::Stage}]
    Source: 'gyre-helped/src/sign.rs' -/
@[reducible]
def _root_.gyre_helped.sign.Stage.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq sign.Stage := {
}

/-- [gyre_helped::sign::{impl core::cmp::PartialEq<gyre_helped::sign::Stage> for gyre_helped::sign::Stage}::eq]:
    Source: 'gyre-helped/src/sign.rs' -/
def _root_.gyre_helped.sign.Stage.Insts.CoreCmpPartialEqStage.eq
  (self : sign.Stage) (other : sign.Stage) : Result Bool := do
  let self1 := read_discriminant self
  let other1 := read_discriminant other
  ok (self1 = other1)

/-- Trait implementation: [gyre_helped::sign::{impl core::cmp::PartialEq<gyre_helped::sign::Stage> for gyre_helped::sign::Stage}]
    Source: 'gyre-helped/src/sign.rs' -/
@[reducible]
impl_def sign.Stage.Insts.CoreCmpPartialEqStage : core.cmp.PartialEq sign.Stage
  sign.Stage := {
  eq := sign.Stage.Insts.CoreCmpPartialEqStage.eq
  ne := core.cmp.PartialEq.ne.trait_default
    sign.Stage.Insts.CoreCmpPartialEqStage
}

/-- [gyre_helped::sign::{impl core::cmp::Eq for gyre_helped::sign::Stage}::assert_fields_are_eq]:
    Source: 'gyre-helped/src/sign.rs' -/
def _root_.gyre_helped.sign.Stage.Insts.CoreCmpEq.assert_fields_are_eq
  (self : sign.Stage) : Result Unit := do
  ok ()

/-- Trait implementation: [gyre_helped::sign::{impl core::cmp::Eq for gyre_helped::sign::Stage}]
    Source: 'gyre-helped/src/sign.rs' -/
@[reducible]
def _root_.gyre_helped.sign.Stage.Insts.CoreCmpEq : core.cmp.Eq sign.Stage := {
  partialEqInst := sign.Stage.Insts.CoreCmpPartialEqStage
  assert_fields_are_eq := sign.Stage.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [gyre_helped::sign::{impl core::fmt::Debug for gyre_helped::sign::Stage}::fmt]:
    Source: 'gyre-helped/src/sign.rs' -/
def _root_.gyre_helped.sign.Stage.Insts.CoreFmtDebug.fmt
  (self : sign.Stage) (f : core.fmt.Formatter) :
  Result ((core.result.Result Unit core.fmt.Error) × core.fmt.Formatter)
  := do
  match self with
  | sign.Stage.Held => core.fmt.Formatter.write_str f (Rust.toStr "Held")
  | sign.Stage.First => core.fmt.Formatter.write_str f (Rust.toStr "First")
  | sign.Stage.Second => core.fmt.Formatter.write_str f (Rust.toStr "Second")

/-- Trait implementation: [gyre_helped::sign::{impl core::fmt::Debug for gyre_helped::sign::Stage}]
    Source: 'gyre-helped/src/sign.rs' -/
@[reducible]
def _root_.gyre_helped.sign.Stage.Insts.CoreFmtDebug : core.fmt.Debug sign.Stage := {
  fmt := sign.Stage.Insts.CoreFmtDebug.fmt
}

/-- [gyre_helped::sign::draw]:
    Source: 'gyre-helped/src/sign.rs' -/
def _root_.gyre_helped.sign.draw
  («private» : Array Std.U8 32#usize) (chain : Array Std.U8 64#usize)
  (signer : Std.U32) :
  Result (extension.Ext 11#usize)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 16#usize [
        103#u8, 121#u8, 114#u8, 101#u8, 45#u8, 104#u8, 101#u8, 108#u8, 112#u8,
        101#u8, 100#u8, 47#u8, 100#u8, 114#u8, 97#u8, 119#u8
        ]))
  let s1 ← lift (Array.to_slice «private»)
  let s2 ← lift (Array.to_slice chain)
  let a ← lift (core.num.U32.to_le_bytes signer)
  let s3 ← lift (Array.to_slice a)
  let s4 ← lift (Array.to_slice (Array.make 3#usize [ s1, s2, s3 ]))
  let v ← hash.values s s4 11#usize
  let s5 := alloc.vec.Vec.deref v
  let g ← extension.Ext.at 11#usize s5 0#usize
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes) v
  ok g

/-- [gyre_helped::sign::weight_of]: loop body 0:
    Source: 'gyre-helped/src/sign.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.sign.weight_of_loop.body
  (signers : Slice Std.U32) (iter : core.ops.range.Range Std.Usize)
  (nodes : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done nodes)
  | some q =>
    let i ← Slice.index_usize signers q
    let i1 ← lift (UScalar.cast .Usize i)
    let i2 ← pack.point i1
    let nodes1 ← alloc.vec.Vec.push nodes i2
    ok (cont (iter1, nodes1))

/-- [gyre_helped::sign::weight_of]: loop 0:
    Source: 'gyre-helped/src/sign.rs' -/
@[rust_loop]
def _root_.gyre_helped.sign.weight_of_loop
  (iter : core.ops.range.Range Std.Usize) (signers : Slice Std.U32)
  (nodes : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, nodes1) => sign.weight_of_loop.body signers iter1 nodes1)
    (iter, nodes)

/-- [gyre_helped::sign::weight_of]:
    Source: 'gyre-helped/src/sign.rs' -/
def _root_.gyre_helped.sign.weight_of
  (signers : Slice Std.U32) («at» : Std.Usize) : Result Std.U32 := do
  let i := Slice.len signers
  let nodes := alloc.vec.Vec.with_capacity Std.U32 i
  let i1 := Slice.len signers
  let nodes1 ←
    sign.weight_of_loop { start := 0#usize, «end» := i1 } signers nodes
  let s := alloc.vec.Vec.deref nodes1
  let s1 ← lift (Array.to_slice (Array.make 1#usize [ 0#u32 ]))
  let v ← pack.weights s s1
  let v1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
      Std.U32)) v 0#usize
  alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v1 «at»

/-- [gyre_helped::sign::formatted]:
    Source: 'gyre-helped/src/sign.rs' -/
def _root_.gyre_helped.sign.formatted
  (context : Slice Std.U8) (message : Slice Std.U8) :
  Result (Option (alloc.vec.Vec Std.U8))
  := do
  let i := Slice.len context
  if i > 255#usize
  then ok none
  else
    let i1 := Slice.len context
    let i2 ← 2#usize + i1
    let i3 := Slice.len message
    let i4 ← i2 + i3
    let out := alloc.vec.Vec.with_capacity Std.U8 i4
    let out1 ← alloc.vec.Vec.push out 0#u8
    let i5 := Slice.len context
    let i6 ← lift (UScalar.cast .U8 i5)
    let out2 ← alloc.vec.Vec.push out1 i6
    let out3 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out2 context
    let out4 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out3 message
    ok (some out4)

/-- [gyre_helped::sign::read_name]:
    Source: 'gyre-helped/src/sign.rs' -/
def _root_.gyre_helped.sign.read_name
  (r : wire.Reader) :
  Result ((core.result.Result ((Array Std.U8 64#usize) × Std.U32 × Std.U32)
    wire.Abort) × wire.Reader)
  := do
  let (r1, r2) ← wire.Reader.digest r
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i ← lift (UScalar.cast .Usize core.num.U32.MAX)
    let (r3, r4) ← wire.Reader.number r2 i
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let group ← lift (UScalar.cast .U32 val1)
      let i1 ← lift (UScalar.cast .Usize core.num.U32.MAX)
      let (r5, r6) ← wire.Reader.number r4 i1
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r5
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        let lane ← lift (UScalar.cast .U32 val2)
        ok (core.result.Result.Ok (val, group, lane), r6)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r7 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            ((Array Std.U8 64#usize) × Std.U32 × Std.U32)
            (core.convert.FromSame wire.Abort) residual
        ok (r7, r6)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r5 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          ((Array Std.U8 64#usize) × Std.U32 × Std.U32) (core.convert.FromSame
          wire.Abort) residual
      ok (r5, r4)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r3 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        ((Array Std.U8 64#usize) × Std.U32 × Std.U32) (core.convert.FromSame
        wire.Abort) residual
    ok (r3, r2)

/-- [gyre_helped::sign::{gyre_helped::sign::Signer}::new]:
    Source: 'gyre-helped/src/sign.rs' -/
def _root_.gyre_helped.sign.Signer.new (key1 : key.HolderKey) : Result sign.Signer := do
  ok
    {
      key := key1,
      nonces := (alloc.vec.Vec.new (Array Std.U8 64#usize)),
      issued := 0#u64,
      attempts := (alloc.vec.Vec.new sign.Attempt)
    }

/-- [gyre_helped::sign::{gyre_helped::sign::Signer}::resume]:
    Source: 'gyre-helped/src/sign.rs' -/
def _root_.gyre_helped.sign.Signer.resume
  (key1 : key.HolderKey) (issued : Std.U64) : Result sign.Signer := do
  let signer ← sign.Signer.new key1
  ok { signer with issued }

/-- [gyre_helped::sign::{gyre_helped::sign::Signer}::issued]:
    Source: 'gyre-helped/src/sign.rs' -/
def _root_.gyre_helped.sign.Signer.impl.issued (self : sign.Signer) : Result Std.U64 := do
  ok self.issued

/-- [gyre_helped::sign::{gyre_helped::sign::Signer}::me]:
    Source: 'gyre-helped/src/sign.rs' -/
def _root_.gyre_helped.sign.Signer.me (self : sign.Signer) : Result Std.Usize := do
  ok self.key.me

/-- [gyre_helped::sign::{gyre_helped::sign::Signer}::nonce]:
    Source: 'gyre-helped/src/sign.rs' -/
def _root_.gyre_helped.sign.Signer.nonce
  (self : sign.Signer) (seed : Array Std.U8 32#usize) :
  Result ((core.result.Result (Array Std.U8 64#usize) wire.Abort) ×
    sign.Signer)
  := do
  if self.issued = core.num.U64.MAX
  then ok (core.result.Result.Err wire.Abort.Rule, self)
  else
    let count ← lift (core.num.U64.to_le_bytes self.issued)
    let i ← self.issued + 1#u64
    let s ←
      lift (Array.to_slice
        (Array.make 24#usize [
          103#u8, 121#u8, 114#u8, 101#u8, 45#u8, 104#u8, 101#u8, 108#u8,
          112#u8, 101#u8, 100#u8, 47#u8, 115#u8, 105#u8, 103#u8, 110#u8,
          101#u8, 114#u8, 45#u8, 110#u8, 111#u8, 110#u8, 99#u8, 101#u8
          ]))
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
        32#usize)) self.key.holders self.key.me
    let s1 ← lift (Array.to_slice a)
    let i1 ← lift (UScalar.cast .U32 self.key.me)
    let a1 ← lift (core.num.U32.to_le_bytes i1)
    let s2 ← lift (Array.to_slice a1)
    let s3 ← lift (Array.to_slice seed)
    let s4 ← lift (Array.to_slice count)
    let s5 ← lift (Array.to_slice (Array.make 4#usize [ s1, s2, s3, s4 ]))
    let a2 ← hash.digest s s5
    let n ← ct.open (Array.Insts.CoreMarkerCopy 64#usize core.marker.CopyU8) a2
    let v ← alloc.vec.Vec.push self.nonces n
    ok (core.result.Result.Ok n, { self with nonces := v, issued := i })

/-- [gyre_helped::sign::{gyre_helped::sign::Signer}::forget_nonce]: loop body 0:
    Source: 'gyre-helped/src/sign.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.sign.Signer.forget_nonce_loop.body
  (v : alloc.vec.Vec (Array Std.U8 64#usize)) (live : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (kept : alloc.vec.Vec (Array Std.U8 64#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U8 64#usize))) (alloc.vec.Vec (Array Std.U8 64#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done kept)
  | some i =>
    if i != live
    then
      let a ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
          Std.U8 64#usize)) v i
      let kept1 ← alloc.vec.Vec.push kept a
      ok (cont (iter1, kept1))
    else ok (cont (iter1, kept))

/-- [gyre_helped::sign::{gyre_helped::sign::Signer}::forget_nonce]: loop 0:
    Source: 'gyre-helped/src/sign.rs' -/
@[rust_loop]
def _root_.gyre_helped.sign.Signer.forget_nonce_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array Std.U8 64#usize)) (live : Std.Usize)
  (kept : alloc.vec.Vec (Array Std.U8 64#usize)) :
  Result (alloc.vec.Vec (Array Std.U8 64#usize))
  := do
  loop
    (fun (iter1, kept1) => sign.Signer.forget_nonce_loop.body v live iter1
      kept1)
    (iter, kept)

/-- [gyre_helped::sign::{gyre_helped::sign::Signer}::forget_nonce]:
    Source: 'gyre-helped/src/sign.rs' -/
def _root_.gyre_helped.sign.Signer.forget_nonce
  (self : sign.Signer) (nonce : Array Std.U8 64#usize) :
  Result (Bool × sign.Signer)
  := do
  let s := alloc.vec.Vec.deref self.nonces
  let live ← hand_off.live_place s nonce
  let i := alloc.vec.Vec.len self.nonces
  let i1 := alloc.vec.Vec.len self.nonces
  let kept := alloc.vec.Vec.with_capacity (Array Std.U8 64#usize) i1
  let i2 := alloc.vec.Vec.len self.nonces
  let kept1 ←
    sign.Signer.forget_nonce_loop { start := 0#usize, «end» := i2 } self.nonces
      live kept
  ok (decide (live < i), { self with nonces := kept1 })

/-- [gyre_helped::sign::{gyre_helped::sign::Signer}::held]:
    Source: 'gyre-helped/src/sign.rs' -/
def _root_.gyre_helped.sign.Signer.held (self : sign.Signer) : Result Std.Usize := do
  ok (alloc.vec.Vec.len self.attempts)

/-- [gyre_helped::sign::{gyre_helped::sign::Signer}::names]: loop body 0:
    Source: 'gyre-helped/src/sign.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.sign.Signer.names_loop.body
  (v : alloc.vec.Vec sign.Attempt) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec ((Array Std.U8 64#usize) × Std.U32 × Std.U32)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    ((Array Std.U8 64#usize) × Std.U32 × Std.U32))) (alloc.vec.Vec ((Array
    Std.U8 64#usize) × Std.U32 × Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice sign.Attempt)
        v i
    let out1 ←
      alloc.vec.Vec.push out (a.share.label, a.share.group, a.share.lane)
    ok (cont (iter1, out1))

/-- [gyre_helped::sign::{gyre_helped::sign::Signer}::names]: loop 0:
    Source: 'gyre-helped/src/sign.rs' -/
@[rust_loop]
def _root_.gyre_helped.sign.Signer.names_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec sign.Attempt)
  (out : alloc.vec.Vec ((Array Std.U8 64#usize) × Std.U32 × Std.U32)) :
  Result (alloc.vec.Vec ((Array Std.U8 64#usize) × Std.U32 × Std.U32))
  := do
  loop
    (fun (iter1, out1) => sign.Signer.names_loop.body v iter1 out1)
    (iter, out)

/-- [gyre_helped::sign::{gyre_helped::sign::Signer}::names]:
    Source: 'gyre-helped/src/sign.rs' -/
def _root_.gyre_helped.sign.Signer.names
  (self : sign.Signer) :
  Result (alloc.vec.Vec ((Array Std.U8 64#usize) × Std.U32 × Std.U32))
  := do
  let i := alloc.vec.Vec.len self.attempts
  let out :=
    alloc.vec.Vec.with_capacity ((Array Std.U8 64#usize) × Std.U32 × Std.U32) i
  let i1 := alloc.vec.Vec.len self.attempts
  sign.Signer.names_loop { start := 0#usize, «end» := i1 } self.attempts out

/-- [gyre_helped::sign::{gyre_helped::sign::Signer}::take]: loop body 0:
    Source: 'gyre-helped/src/sign.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.sign.Signer.take_loop.body
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec sign.Attempt)
  (shares : alloc.vec.Vec hand_off.Share) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    sign.Attempt) × (alloc.vec.Vec hand_off.Share)) (alloc.vec.Vec
    sign.Attempt))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some _ =>
    let (o1, shares1) ← alloc.vec.Vec.pop Global shares
    match o1 with
    | none => ok (cont (iter1, v, shares1))
    | some share =>
      let a := Array.repeat 64#usize 0#u8
      let a1 := Array.repeat 64#usize 0#u8
      let a2 := Array.repeat 64#usize 0#u8
      let a3 := Array.repeat 256#usize 0#u32
      let v1 ←
        alloc.vec.Vec.push v
          ({
             share,
             stage := sign.Stage.Held,
             mu := a,
             chain := a1,
             e := (alloc.vec.Vec.new Std.U32),
             w1 := (alloc.vec.Vec.new Std.U32),
             c_tilde := a2,
             c_hat := a3
           } : sign.Attempt)
      ok (cont (iter1, v1, shares1))

/-- [gyre_helped::sign::{gyre_helped::sign::Signer}::take]: loop 0:
    Source: 'gyre-helped/src/sign.rs' -/
@[rust_loop]
def _root_.gyre_helped.sign.Signer.take_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec sign.Attempt)
  (shares : alloc.vec.Vec hand_off.Share) :
  Result (alloc.vec.Vec sign.Attempt)
  := do
  loop
    (fun (iter1, v1, shares1) => sign.Signer.take_loop.body iter1 v1 shares1)
    (iter, v, shares)

/-- [gyre_helped::sign::{gyre_helped::sign::Signer}::take]:
    Source: 'gyre-helped/src/sign.rs' -/
def _root_.gyre_helped.sign.Signer.take
  (self : sign.Signer) («public» : key.Public) (incoming : Slice Std.U8) :
  Result ((core.result.Result Std.Usize wire.Abort) × sign.Signer)
  := do
  let (r, v) ← hand_off.accept «public» self.key self.nonces incoming
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let n := alloc.vec.Vec.len val
    let v1 ←
      sign.Signer.take_loop { start := 0#usize, «end» := n } self.attempts val
    ok (core.result.Result.Ok n, { self with nonces := v, attempts := v1 })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Std.Usize (core.convert.FromSame wire.Abort) residual
    ok (r1, { self with nonces := v })

/-- [gyre_helped::sign::{gyre_helped::sign::Signer}::take_attempt]: loop body 0:
    Source: 'gyre-helped/src/sign.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.sign.Signer.take_attempt_loop0.body
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec sign.Attempt)
  (after : alloc.vec.Vec sign.Attempt) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    sign.Attempt) × (alloc.vec.Vec sign.Attempt)) ((alloc.vec.Vec sign.Attempt)
    × (alloc.vec.Vec sign.Attempt)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v, after))
  | some _ =>
    let (o1, v1) ← alloc.vec.Vec.pop Global v
    match o1 with
    | none => ok (cont (iter1, v1, after))
    | some a =>
      let after1 ← alloc.vec.Vec.push after a
      ok (cont (iter1, v1, after1))

/-- [gyre_helped::sign::{gyre_helped::sign::Signer}::take_attempt]: loop 0:
    Source: 'gyre-helped/src/sign.rs' -/
@[rust_loop]
def _root_.gyre_helped.sign.Signer.take_attempt_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec sign.Attempt)
  (after : alloc.vec.Vec sign.Attempt) :
  Result ((alloc.vec.Vec sign.Attempt) × (alloc.vec.Vec sign.Attempt))
  := do
  loop
    (fun (iter1, v1, after1) => sign.Signer.take_attempt_loop0.body iter1 v1
      after1)
    (iter, v, after)

/-- [gyre_helped::sign::{gyre_helped::sign::Signer}::take_attempt]: loop body 1:
    Source: 'gyre-helped/src/sign.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.sign.Signer.take_attempt_loop1.body
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec sign.Attempt)
  (after : alloc.vec.Vec sign.Attempt) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    sign.Attempt) × (alloc.vec.Vec sign.Attempt)) (alloc.vec.Vec sign.Attempt))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some _ =>
    let (o1, after1) ← alloc.vec.Vec.pop Global after
    match o1 with
    | none => ok (cont (iter1, v, after1))
    | some a => let v1 ← alloc.vec.Vec.push v a
                ok (cont (iter1, v1, after1))

/-- [gyre_helped::sign::{gyre_helped::sign::Signer}::take_attempt]: loop 1:
    Source: 'gyre-helped/src/sign.rs' -/
@[rust_loop]
def _root_.gyre_helped.sign.Signer.take_attempt_loop1
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec sign.Attempt)
  (after : alloc.vec.Vec sign.Attempt) :
  Result (alloc.vec.Vec sign.Attempt)
  := do
  loop
    (fun (iter1, v1, after1) => sign.Signer.take_attempt_loop1.body iter1 v1
      after1)
    (iter, v, after)

/-- [gyre_helped::sign::{gyre_helped::sign::Signer}::take_attempt]:
    Source: 'gyre-helped/src/sign.rs' -/
def _root_.gyre_helped.sign.Signer.take_attempt
  (self : sign.Signer) (i : Std.Usize) :
  Result ((Option sign.Attempt) × sign.Signer)
  := do
  let n := alloc.vec.Vec.len self.attempts
  let after := alloc.vec.Vec.with_capacity sign.Attempt n
  let i1 ← i + 1#usize
  let (v, after1) ←
    sign.Signer.take_attempt_loop0 { start := i1, «end» := n } self.attempts
      after
  let (taken, v1) ← alloc.vec.Vec.pop Global v
  let i2 := alloc.vec.Vec.len after1
  let v2 ←
    sign.Signer.take_attempt_loop1 { start := 0#usize, «end» := i2 } v1 after1
  ok (taken, { self with attempts := v2 })

/-- [gyre_helped::sign::{gyre_helped::sign::Signer}::find]: loop body 0:
    Source: 'gyre-helped/src/sign.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.sign.Signer.find_loop.body
  (v : alloc.vec.Vec sign.Attempt) (label : Array Std.U8 64#usize)
  (group : Std.U32) (lane : Std.U32) (iter : core.ops.range.Range Std.Usize)
  («at» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «at»)
  | some i =>
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice sign.Attempt)
        v i
    let i1 := alloc.vec.Vec.len v
    if «at» = i1
    then
      let b ←
        core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8
          a.share.label label
      if b
      then
        if a.share.group = group
        then
          if a.share.lane = lane
          then ok (cont (iter1, i))
          else ok (cont (iter1, «at»))
        else ok (cont (iter1, «at»))
      else ok (cont (iter1, «at»))
    else ok (cont (iter1, «at»))

/-- [gyre_helped::sign::{gyre_helped::sign::Signer}::find]: loop 0:
    Source: 'gyre-helped/src/sign.rs' -/
@[rust_loop]
def _root_.gyre_helped.sign.Signer.find_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec sign.Attempt)
  (label : Array Std.U8 64#usize) (group : Std.U32) (lane : Std.U32)
  («at» : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, at1) => sign.Signer.find_loop.body v label group lane iter1
      at1)
    (iter, «at»)

/-- [gyre_helped::sign::{gyre_helped::sign::Signer}::find]:
    Source: 'gyre-helped/src/sign.rs' -/
def _root_.gyre_helped.sign.Signer.find
  (self : sign.Signer) (label : Array Std.U8 64#usize) (group : Std.U32)
  (lane : Std.U32) :
  Result Std.Usize
  := do
  let «at» := alloc.vec.Vec.len self.attempts
  let i := alloc.vec.Vec.len self.attempts
  sign.Signer.find_loop { start := 0#usize, «end» := i } self.attempts label
    group lane «at»

/-- [gyre_helped::sign::{gyre_helped::sign::Signer}::close]:
    Source: 'gyre-helped/src/sign.rs' -/
def _root_.gyre_helped.sign.Signer.close
  (self : sign.Signer) (label : Array Std.U8 64#usize) (group : Std.U32)
  (lane : Std.U32) :
  Result (Bool × sign.Signer)
  := do
  let i ← sign.Signer.find self label group lane
  let i1 := alloc.vec.Vec.len self.attempts
  if i = i1
  then ok (false, self)
  else let (_, self1) ← sign.Signer.take_attempt self i
       ok (true, self1)

/-- [gyre_helped::sign::{gyre_helped::sign::Signer}::at_stage]:
    Source: 'gyre-helped/src/sign.rs' -/
def _root_.gyre_helped.sign.Signer.at_stage
  (self : sign.Signer) (label : Array Std.U8 64#usize) (group : Std.U32)
  (lane : Std.U32) (stage : sign.Stage) :
  Result (core.result.Result Std.Usize wire.Abort)
  := do
  let i ← sign.Signer.find self label group lane
  let i1 := alloc.vec.Vec.len self.attempts
  if i = i1
  then ok (core.result.Result.Err wire.Abort.Step)
  else
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice sign.Attempt)
        self.attempts i
    let b ←
      core.cmp.PartialEq.ne.trait_default
        sign.Stage.Insts.CoreCmpPartialEqStage a.stage stage
    if b
    then ok (core.result.Result.Err wire.Abort.Step)
    else ok (core.result.Result.Ok i)

/-- [gyre_helped::sign::{gyre_helped::sign::Signer}::pad]: loop body 1:
    Source: 'gyre-helped/src/sign.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.sign.Signer.pad_loop0_loop0.body
  (me : Std.U32) (other : Std.U32) (v : alloc.vec.Vec Std.U32)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    let i ←
      if me < other
      then
        do
        let i1 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
            out c
        let i2 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v
            c
        mldsa.ring.add i1 i2
      else
        do
        let i1 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
            out c
        let i2 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v
            c
        mldsa.ring.sub i1 i2
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
        out c
    let out1 := index_mut_back i
    ok (cont (iter1, out1))

/-- [gyre_helped::sign::{gyre_helped::sign::Signer}::pad]: loop 1:
    Source: 'gyre-helped/src/sign.rs' -/
@[rust_loop]
def _root_.gyre_helped.sign.Signer.pad_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (me : Std.U32)
  (out : alloc.vec.Vec Std.U32) (other : Std.U32) (v : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1) => sign.Signer.pad_loop0_loop0.body me other v iter1
      out1)
    (iter, out)

/-- [gyre_helped::sign::{gyre_helped::sign::Signer}::pad]: loop body 0:
    Source: 'gyre-helped/src/sign.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.sign.Signer.pad_loop0.body
  (v : alloc.vec.Vec (Array Std.U8 32#usize)) (signers : Slice Std.U32)
  (chain : Array Std.U8 64#usize) (n : Std.Usize) (me : Std.U32)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some q =>
    let other ← Slice.index_usize signers q
    if other != me
    then
      let (low, high) ← if me < other
                        then ok (me, other)
                        else ok (other, me)
      let i ← lift (UScalar.cast .Usize other)
      let key1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
          Std.U8 32#usize)) v i
      let s ←
        lift (Array.to_slice
          (Array.make 15#usize [
            103#u8, 121#u8, 114#u8, 101#u8, 45#u8, 104#u8, 101#u8, 108#u8,
            112#u8, 101#u8, 100#u8, 47#u8, 112#u8, 97#u8, 100#u8
            ]))
      let s1 ← lift (Array.to_slice key1)
      let a ← lift (core.num.U32.to_le_bytes low)
      let s2 ← lift (Array.to_slice a)
      let a1 ← lift (core.num.U32.to_le_bytes high)
      let s3 ← lift (Array.to_slice a1)
      let s4 ← lift (Array.to_slice chain)
      let s5 ← lift (Array.to_slice (Array.make 4#usize [ s1, s2, s3, s4 ]))
      let v1 ← hash.values s s5 n
      let out1 ←
        sign.Signer.pad_loop0_loop0 { start := 0#usize, «end» := n } me out
          other v1
      let _ ←
        alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
          U32.Insts.ZeroizeDefaultIsZeroes) v1
      ok (cont (iter1, out1))
    else ok (cont (iter1, out))

/-- [gyre_helped::sign::{gyre_helped::sign::Signer}::pad]: loop 0:
    Source: 'gyre-helped/src/sign.rs' -/
@[rust_loop]
def _root_.gyre_helped.sign.Signer.pad_loop0
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array Std.U8 32#usize)) (signers : Slice Std.U32)
  (chain : Array Std.U8 64#usize) (n : Std.Usize) (me : Std.U32)
  (out : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1) => sign.Signer.pad_loop0.body v signers chain n me iter1
      out1)
    (iter, out)

/-- [gyre_helped::sign::{gyre_helped::sign::Signer}::pad]:
    Source: 'gyre-helped/src/sign.rs' -/
def _root_.gyre_helped.sign.Signer.pad
  (self : sign.Signer) (signers : Slice Std.U32)
  (chain : Array Std.U8 64#usize) (n : Std.Usize) :
  Result (alloc.vec.Vec Std.U32)
  := do
  let me ← lift (UScalar.cast .U32 self.key.me)
  let out ← alloc.vec.from_elem core.clone.CloneU32 0#u32 n
  let i := Slice.len signers
  sign.Signer.pad_loop0 { start := 0#usize, «end» := i } self.key.holders
    signers chain n me out

/-- [gyre_helped::sign::{gyre_helped::sign::Signer}::padded]: loop body 0:
    Source: 'gyre-helped/src/sign.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.sign.Signer.padded_loop.body
  (pad : alloc.vec.Vec Std.U32) (iter : core.ops.range.Range Std.Usize)
  (values : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done values)
  | some c =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
        values c
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) pad c
    let i2 ← mldsa.ring.add i i1
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
        values c
    let values1 := index_mut_back i2
    ok (cont (iter1, values1))

/-- [gyre_helped::sign::{gyre_helped::sign::Signer}::padded]: loop 0:
    Source: 'gyre-helped/src/sign.rs' -/
@[rust_loop]
def _root_.gyre_helped.sign.Signer.padded_loop
  (iter : core.ops.range.Range Std.Usize) (values : alloc.vec.Vec Std.U32)
  (pad : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, values1) => sign.Signer.padded_loop.body pad iter1 values1)
    (iter, values)

/-- [gyre_helped::sign::{gyre_helped::sign::Signer}::padded]:
    Source: 'gyre-helped/src/sign.rs' -/
def _root_.gyre_helped.sign.Signer.padded
  (self : sign.Signer) (signers : Slice Std.U32)
  (chain : Array Std.U8 64#usize) (values : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := alloc.vec.Vec.len values
  let pad ← sign.Signer.pad self signers chain i
  let i1 := alloc.vec.Vec.len values
  let values1 ←
    sign.Signer.padded_loop { start := 0#usize, «end» := i1 } values pad
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes) pad
  let w ← wire.Writer.new
  let s := alloc.vec.Vec.deref values1
  let w1 ← wire.Writer.values w s
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes) values1
  wire.Writer.finish w1

/-- [gyre_helped::sign::{gyre_helped::sign::Signer}::round1]:
    Source: 'gyre-helped/src/sign.rs' -/
def _root_.gyre_helped.sign.Signer.round1
  (self : sign.Signer) («public» : key.Public) (formatted : Slice Std.U8)
  (incoming : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) wire.Abort) × sign.Signer)
  := do
  let b ← key.HolderKey.serves self.key «public»
  if b
  then
    let r ← wire.Reader.new incoming
    let (r1, r2) ← sign.read_name r
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let (label, group, lane) := val
      let i ← lift (UScalar.cast .Usize core.num.U32.MAX)
      let (r3, r4) ← wire.Reader.number r2 i
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let (r5, r6) ← wire.Reader.impl.bytes r4 val1
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r5
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue val2 =>
          let r7 ← wire.Reader.end r6
          let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r7
          match cf3 with
          | core.ops.control_flow.ControlFlow.Continue _ =>
            let b1 ←
              core.cmp.impls.PartialEqShared.ne
                (Slice.Insts.CoreCmpPartialEqSlice core.cmp.PartialEqU8) val2
                formatted
            if b1
            then ok (core.result.Result.Err wire.Abort.Message, self)
            else
              let r8 ←
                sign.Signer.at_stage self label group lane sign.Stage.Held
              let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r8
              match cf4 with
              | core.ops.control_flow.ControlFlow.Continue val3 =>
                let chain ← sign.first_link label group lane formatted
                let a ←
                  alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                    sign.Attempt) self.attempts val3
                let i1 ← sign.AT_E
                let i2 ← i1 + key.E_VALUES
                let i3 ← sign.AT_E
                let s ←
                  alloc.vec.Vec.index
                    (core.slice.index.SliceIndexRangeUsizeSlice Std.U32)
                    a.share.values { start := i3, «end» := i2 }
                let values ← alloc.slice.Slice.to_vec core.clone.CloneU32 s
                let a1 ←
                  alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                    sign.Attempt) self.attempts val3
                let v ←
                  alloc.vec.CloneVec.clone core.clone.CloneU32 a1.share.signers
                let s1 := alloc.vec.Vec.deref v
                let out ← sign.Signer.padded self s1 chain values
                let (a2, index_mut_back) ←
                  alloc.vec.Vec.index_mut
                    (core.slice.index.SliceIndexUsizeSlice sign.Attempt)
                    self.attempts val3
                let a3 ← mldsa.hash.mu_internal «public».stock.tr formatted
                let v1 :=
                  index_mut_back
                    { a2 with stage := sign.Stage.First, mu := a3, chain }
                ok (core.result.Result.Ok out, { self with attempts := v1 })
              | core.ops.control_flow.ControlFlow.Break residual =>
                let r9 ←
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                    (alloc.vec.Vec Std.U8) (core.convert.FromSame wire.Abort)
                    residual
                ok (r9, self)
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r8 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                (alloc.vec.Vec Std.U8) (core.convert.FromSame wire.Abort)
                residual
            ok (r8, self)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r7 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (alloc.vec.Vec Std.U8) (core.convert.FromSame wire.Abort)
              residual
          ok (r7, self)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r5 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec Std.U8) (core.convert.FromSame wire.Abort) residual
        ok (r5, self)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r3 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame wire.Abort) residual
      ok (r3, self)
  else ok (core.result.Result.Err wire.Abort.Rule, self)

/-- [gyre_helped::sign::responses]: loop body 1:
    Source: 'gyre-helped/src/sign.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.sign.responses_loop0_loop0.body
  (lambda : Std.U32) (i : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (s_hat : Array (Array Std.U32 256#usize) 5#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U32
    256#usize) 5#usize)) (Array (Array Std.U32 256#usize) 5#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done s_hat)
  | some j =>
    let a ← Array.index_usize s_hat i
    let i1 ← Array.index_usize a j
    let i2 ← mldsa.ring.mul i1 lambda
    let (a1, index_mut_back) ← Array.index_mut_usize s_hat i
    let a2 ← Array.update a1 j i2
    let a3 := index_mut_back a2
    ok (cont (iter1, a3))

/-- [gyre_helped::sign::responses]: loop 1:
    Source: 'gyre-helped/src/sign.rs' -/
@[rust_loop]
def _root_.gyre_helped.sign.responses_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (lambda : Std.U32)
  (s_hat : Array (Array Std.U32 256#usize) 5#usize) (i : Std.Usize) :
  Result (Array (Array Std.U32 256#usize) 5#usize)
  := do
  loop
    (fun (iter1, s_hat1) => sign.responses_loop0_loop0.body lambda i iter1
      s_hat1)
    (iter, s_hat)

/-- [gyre_helped::sign::responses]: loop body 0:
    Source: 'gyre-helped/src/sign.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.sign.responses_loop0.body
  (key1 : key.HolderKey) (lambda : Std.U32)
  (iter : core.ops.range.Range Std.Usize)
  (s_hat : Array (Array Std.U32 256#usize) 5#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U32
    256#usize) 5#usize)) (Array (Array Std.U32 256#usize) 5#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done s_hat)
  | some i =>
    let s := alloc.vec.Vec.deref key1.s1
    let a ← key.poly_of s i
    let a1 ← Array.update s_hat i a
    let s_hat1 ←
      sign.responses_loop0_loop0 { start := 0#usize, «end» := 256#usize }
        lambda a1 i
    let (a2, index_mut_back) ← Array.index_mut_usize s_hat1 i
    let a3 ← mldsa.ring.ntt a2
    let a4 := index_mut_back a3
    ok (cont (iter1, a4))

/-- [gyre_helped::sign::responses]: loop 0:
    Source: 'gyre-helped/src/sign.rs' -/
@[rust_loop]
def _root_.gyre_helped.sign.responses_loop0
  (iter : core.ops.range.Range Std.Usize) (key1 : key.HolderKey)
  (lambda : Std.U32) (s_hat : Array (Array Std.U32 256#usize) 5#usize) :
  Result (Array (Array Std.U32 256#usize) 5#usize)
  := do
  loop
    (fun (iter1, s_hat1) => sign.responses_loop0.body key1 lambda iter1 s_hat1)
    (iter, s_hat)

/-- [gyre_helped::sign::responses]: loop body 3:
    Source: 'gyre-helped/src/sign.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.sign.responses_loop1_loop0.body
  (share : hand_off.Share) (i : Std.Usize) (p : Array Std.U32 256#usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (hand_off.Share × (alloc.vec.Vec Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (share, out))
  | some j =>
    let i1 ← 256#usize * i
    let i2 ← sign.AT_XI + i1
    let i3 ← i2 + j
    let i4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
        share.values i3
    let i5 ← Array.index_usize p j
    let i6 ← mldsa.ring.mul 8#u32 i5
    let i7 ← mldsa.ring.add i4 i6
    let out1 ← alloc.vec.Vec.push out i7
    ok (cont (iter1, out1))

/-- [gyre_helped::sign::responses]: loop 3:
    Source: 'gyre-helped/src/sign.rs' -/
@[rust_loop]
def _root_.gyre_helped.sign.responses_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) (share : hand_off.Share)
  (out : alloc.vec.Vec Std.U32) (i : Std.Usize) (p : Array Std.U32 256#usize) :
  Result (hand_off.Share × (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, out1) => sign.responses_loop1_loop0.body share i p iter1 out1)
    (iter, out)

/-- [gyre_helped::sign::responses]: loop body 2:
    Source: 'gyre-helped/src/sign.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.sign.responses_loop1.body
  (c_hat : Array Std.U32 256#usize)
  (s_hat : Array (Array Std.U32 256#usize) 5#usize)
  (iter : core.ops.range.Range Std.Usize) (share : hand_off.Share)
  (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × hand_off.Share ×
    (alloc.vec.Vec Std.U32)) (hand_off.Share × (alloc.vec.Vec Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (share, out))
  | some i =>
    let a ← Array.index_usize s_hat i
    let p ← mldsa.ring.product c_hat a
    let p1 ← mldsa.ring.intt p
    let (share1, out1) ←
      sign.responses_loop1_loop0 { start := 0#usize, «end» := 256#usize } share
        out i p1
    let _ ←
      Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes) p1
    ok (cont (iter1, share1, out1))

/-- [gyre_helped::sign::responses]: loop 2:
    Source: 'gyre-helped/src/sign.rs' -/
@[rust_loop]
def _root_.gyre_helped.sign.responses_loop1
  (iter : core.ops.range.Range Std.Usize) (share : hand_off.Share)
  (c_hat : Array Std.U32 256#usize)
  (s_hat : Array (Array Std.U32 256#usize) 5#usize)
  (out : alloc.vec.Vec Std.U32) :
  Result (hand_off.Share × (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, share1, out1) => sign.responses_loop1.body c_hat s_hat iter1
      share1 out1)
    (iter, share, out)

/-- [gyre_helped::sign::responses]: loop body 5:
    Source: 'gyre-helped/src/sign.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.sign.responses_loop2_loop0.body
  (share : hand_off.Share) (r : Std.Usize) (p : Array Std.U32 256#usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (hand_off.Share × (alloc.vec.Vec Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (share, out))
  | some j =>
    let i ← 256#usize * r
    let i1 ← sign.AT_X + i
    let i2 ← i1 + j
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
        share.values i2
    let i4 ← Array.index_usize p j
    let i5 ← mldsa.ring.mul 16#u32 i4
    let i6 ← mldsa.ring.add i3 i5
    let out1 ← alloc.vec.Vec.push out i6
    ok (cont (iter1, out1))

/-- [gyre_helped::sign::responses]: loop 5:
    Source: 'gyre-helped/src/sign.rs' -/
@[rust_loop]
def _root_.gyre_helped.sign.responses_loop2_loop0
  (iter : core.ops.range.Range Std.Usize) (share : hand_off.Share)
  (out : alloc.vec.Vec Std.U32) (r : Std.Usize) (p : Array Std.U32 256#usize) :
  Result (hand_off.Share × (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, out1) => sign.responses_loop2_loop0.body share r p iter1 out1)
    (iter, out)

/-- [gyre_helped::sign::responses]: loop body 4:
    Source: 'gyre-helped/src/sign.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.sign.responses_loop2.body
  (c_hat : Array Std.U32 256#usize)
  (as_hat : Array (Array Std.U32 256#usize) 6#usize)
  (iter : core.ops.range.Range Std.Usize) (share : hand_off.Share)
  (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × hand_off.Share ×
    (alloc.vec.Vec Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some r =>
    let a ← Array.index_usize as_hat r
    let p ← mldsa.ring.product c_hat a
    let p1 ← mldsa.ring.intt p
    let (share1, out1) ←
      sign.responses_loop2_loop0 { start := 0#usize, «end» := 256#usize } share
        out r p1
    let _ ←
      Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes) p1
    ok (cont (iter1, share1, out1))

/-- [gyre_helped::sign::responses]: loop 4:
    Source: 'gyre-helped/src/sign.rs' -/
@[rust_loop]
def _root_.gyre_helped.sign.responses_loop2
  (iter : core.ops.range.Range Std.Usize) (share : hand_off.Share)
  (c_hat : Array Std.U32 256#usize)
  (as_hat : Array (Array Std.U32 256#usize) 6#usize)
  (out : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, share1, out1) => sign.responses_loop2.body c_hat as_hat iter1
      share1 out1)
    (iter, share, out)

/-- [gyre_helped::sign::responses]:
    Source: 'gyre-helped/src/sign.rs' -/
def _root_.gyre_helped.sign.responses
  («public» : key.Public) (key1 : key.HolderKey) (share : hand_off.Share)
  (lambda : Std.U32) (c_hat : Array Std.U32 256#usize) :
  Result (alloc.vec.Vec Std.U32)
  := do
  let a := Array.repeat 256#usize 0#u32
  let s_hat := Array.repeat 5#usize a
  let s_hat1 ←
    sign.responses_loop0 { start := 0#usize, «end» := 5#usize } key1 lambda
      s_hat
  let a1 := Array.repeat 256#usize 0#u32
  let as_hat := Array.repeat 6#usize a1
  let s ← lift (Array.to_slice s_hat1)
  let (s1, to_slice_mut_back) ← lift (Array.to_slice_mut as_hat)
  let s2 ← mldsa.ring.Matrix.times_ntt «public».stock.a s s1
  let i ← key.N1 + key.N2
  let out := alloc.vec.Vec.with_capacity Std.U32 i
  let as_hat1 := to_slice_mut_back s2
  let (share1, out1) ←
    sign.responses_loop1 { start := 0#usize, «end» := 5#usize } share c_hat
      s_hat1 out
  let out2 ←
    sign.responses_loop2 { start := 0#usize, «end» := 6#usize } share1 c_hat
      as_hat1 out1
  let _ ←
    Array.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize 256#usize
      (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) s_hat1
  let _ ←
    Array.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize 256#usize
      (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) as_hat1
  ok out2

/-- [gyre_helped::sign::{gyre_helped::sign::Signer}::round2]:
    Source: 'gyre-helped/src/sign.rs' -/
def _root_.gyre_helped.sign.Signer.round2
  (self : sign.Signer) («public» : key.Public) (incoming : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) wire.Abort) × sign.Signer)
  := do
  let b ← key.HolderKey.serves self.key «public»
  if b
  then
    let r ← wire.Reader.new incoming
    let (r1, r2) ← sign.read_name r
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let (label, group, lane) := val
      let (r3, r4) ← wire.Reader.values r2 key.E_VALUES
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let r5 ← wire.Reader.end r4
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r5
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          let s := alloc.vec.Vec.deref val1
          let digits ← sign.digits_of s
          let r6 ← sign.Signer.at_stage self label group lane sign.Stage.First
          let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r6
          match cf3 with
          | core.ops.control_flow.ControlFlow.Continue val2 =>
            let a ←
              alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                sign.Attempt) self.attempts val2
            let s1 := alloc.vec.Vec.deref a.share.d_low
            let s2 := alloc.vec.Vec.deref digits
            let w1 ← public_test.w1_of s1 s2
            let a1 ←
              alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                sign.Attempt) self.attempts val2
            let s3 := alloc.vec.Vec.deref w1
            let (c_tilde, c_hat) ← sign.challenge a1.mu s3
            let a2 ←
              alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                sign.Attempt) self.attempts val2
            let s4 := alloc.vec.Vec.deref val1
            let chain ← sign.next_link a2.chain s4
            let a3 ←
              alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                sign.Attempt) self.attempts val2
            let signers ←
              alloc.vec.CloneVec.clone core.clone.CloneU32 a3.share.signers
            let s5 := alloc.vec.Vec.deref signers
            let s6 := alloc.vec.Vec.deref signers
            let i ← lift (UScalar.cast .U32 self.key.me)
            let i1 ← hand_off.place_of s6 i
            let lambda ← sign.weight_of s5 i1
            let a4 ←
              alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                sign.Attempt) self.attempts val2
            let values ← sign.responses «public» self.key a4.share lambda c_hat
            let s7 := alloc.vec.Vec.deref signers
            let out ← sign.Signer.padded self s7 chain values
            let (a5, index_mut_back) ←
              alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
                sign.Attempt) self.attempts val2
            let v :=
              index_mut_back
                {
                  a5
                    with
                    stage := sign.Stage.Second,
                    chain,
                    e := val1,
                    w1,
                    c_tilde,
                    c_hat
                }
            ok (core.result.Result.Ok out, { self with attempts := v })
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r7 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                (alloc.vec.Vec Std.U8) (core.convert.FromSame wire.Abort)
                residual
            ok (r7, self)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r6 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (alloc.vec.Vec Std.U8) (core.convert.FromSame wire.Abort)
              residual
          ok (r6, self)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r5 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec Std.U8) (core.convert.FromSame wire.Abort) residual
        ok (r5, self)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r3 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame wire.Abort) residual
      ok (r3, self)
  else ok (core.result.Result.Err wire.Abort.Rule, self)

/-- [gyre_helped::sign::{gyre_helped::sign::Signer}::sigma_term]:
    Source: 'gyre-helped/src/sign.rs' -/
def _root_.gyre_helped.sign.Signer.sigma_term
  (self : sign.Signer) (i : Std.Usize) (c_hat : Array Std.U32 256#usize) :
  Result (extension.Ext 11#usize)
  := do
  let v ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
      (extension.Ext 11#usize))) self.key.sigma i
  let s := alloc.vec.Vec.deref v
  key.against s c_hat

/-- [gyre_helped::sign::{gyre_helped::sign::Signer}::round3]: loop body 0:
    Source: 'gyre-helped/src/sign.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.sign.Signer.round3_loop0.body
  (hide : alloc.vec.Vec Std.U32) (iter : core.ops.range.Range Std.Usize)
  (values : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done values)
  | some c =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
        values c
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) hide
        c
    let i2 ← mldsa.ring.add i i1
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
        values c
    let values1 := index_mut_back i2
    ok (cont (iter1, values1))

/-- [gyre_helped::sign::{gyre_helped::sign::Signer}::round3]: loop 0:
    Source: 'gyre-helped/src/sign.rs' -/
@[rust_loop]
def _root_.gyre_helped.sign.Signer.round3_loop0
  (iter : core.ops.range.Range Std.Usize) (values : alloc.vec.Vec Std.U32)
  (hide : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, values1) => sign.Signer.round3_loop0.body hide iter1 values1)
    (iter, values)

/-- [gyre_helped::sign::{gyre_helped::sign::Signer}::round3]: loop body 1:
    Source: 'gyre-helped/src/sign.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.sign.Signer.round3_loop1.body
  (v : alloc.vec.Vec (extension.Ext 11#usize))
  (iter : core.ops.range.Range Std.Usize)
  (diff : alloc.vec.Vec (extension.Ext 11#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (extension.Ext 11#usize))) (alloc.vec.Vec (extension.Ext 11#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done diff)
  | some p =>
    let e ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (extension.Ext
        11#usize)) diff p
    let e1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (extension.Ext
        11#usize)) v p
    let e2 ← extension.Ext.minus e e1
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (extension.Ext 11#usize)) diff p
    let diff1 := index_mut_back e2
    ok (cont (iter1, diff1))

/-- [gyre_helped::sign::{gyre_helped::sign::Signer}::round3]: loop 1:
    Source: 'gyre-helped/src/sign.rs' -/
@[rust_loop]
def _root_.gyre_helped.sign.Signer.round3_loop1
  (iter : core.ops.range.Range Std.Usize)
  (diff : alloc.vec.Vec (extension.Ext 11#usize))
  (v : alloc.vec.Vec (extension.Ext 11#usize)) :
  Result (alloc.vec.Vec (extension.Ext 11#usize))
  := do
  loop
    (fun (iter1, diff1) => sign.Signer.round3_loop1.body v iter1 diff1)
    (iter, diff)

/-- [gyre_helped::sign::{gyre_helped::sign::Signer}::round3]: loop body 2:
    Source: 'gyre-helped/src/sign.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.sign.Signer.round3_loop2.body
  (i : Std.Usize) (a : Array Std.U8 64#usize) (v : alloc.vec.Vec Std.U32)
  (v1 : alloc.vec.Vec (alloc.vec.Vec (extension.Ext 11#usize)))
  (v2 : alloc.vec.Vec (extension.Ext 11#usize))
  (v3 : alloc.vec.Vec (Array Std.U8 32#usize))
  (v4 : alloc.vec.Vec (Array Std.U8 32#usize)) (p : key.Pin)
  (v5 : alloc.vec.Vec (Array Std.U8 64#usize)) (i1 : Std.U64)
  (v6 : alloc.vec.Vec sign.Attempt) (v7 : alloc.vec.Vec Std.U32)
  (a1 : Array Std.U32 256#usize) (signers : alloc.vec.Vec Std.U32)
  («at» : Std.Usize) (opening : extension.Ext 11#usize) (lambda : Std.U32)
  (iter : core.ops.range.Range Std.Usize) (values : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done values)
  | some q =>
    let s := alloc.vec.Vec.deref v7
    let i2 ← 11#usize * q
    let i3 ← sign.AT_TAGS
    let i4 ← i3 + i2
    let lock ← extension.Ext.at 11#usize s i4
    let i5 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
        signers q
    let i6 ← lift (UScalar.cast .Usize i5)
    let e ←
      sign.Signer.sigma_term
        {
          key :=
            {
              me := i,
              kid := a,
              s1 := v,
              sigma := v1,
              k := v2,
              holders := v3,
              helpers := v4,
              pin := p
            },
          nonces := v5,
          issued := i1,
          attempts := v6
        } i6 a1
    let e1 ← extension.Ext.scale e lambda
    let lock1 ← extension.Ext.plus lock e1
    let lock2 ← if q = «at»
                then extension.Ext.plus lock1 opening
                else ok lock1
    let values1 ← extension.Ext.push_to lock2 values
    ok (cont (iter1, values1))

/-- [gyre_helped::sign::{gyre_helped::sign::Signer}::round3]: loop 2:
    Source: 'gyre-helped/src/sign.rs' -/
@[rust_loop]
def _root_.gyre_helped.sign.Signer.round3_loop2
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (a : Array Std.U8 64#usize) (v : alloc.vec.Vec Std.U32)
  (v1 : alloc.vec.Vec (alloc.vec.Vec (extension.Ext 11#usize)))
  (v2 : alloc.vec.Vec (extension.Ext 11#usize))
  (v3 : alloc.vec.Vec (Array Std.U8 32#usize))
  (v4 : alloc.vec.Vec (Array Std.U8 32#usize)) (p : key.Pin)
  (v5 : alloc.vec.Vec (Array Std.U8 64#usize)) (i1 : Std.U64)
  (v6 : alloc.vec.Vec sign.Attempt) (v7 : alloc.vec.Vec Std.U32)
  (a1 : Array Std.U32 256#usize) (signers : alloc.vec.Vec Std.U32)
  («at» : Std.Usize) (values : alloc.vec.Vec Std.U32)
  (opening : extension.Ext 11#usize) (lambda : Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, values1) => sign.Signer.round3_loop2.body i a v v1 v2 v3 v4 p
      v5 i1 v6 v7 a1 signers «at» opening lambda iter1 values1)
    (iter, values)

/-- [gyre_helped::sign::{gyre_helped::sign::Signer}::round3]:
    Source: 'gyre-helped/src/sign.rs' -/
def _root_.gyre_helped.sign.Signer.round3
  (self : sign.Signer) («public» : key.Public) (incoming : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) wire.Abort) × sign.Signer)
  := do
  let b ← key.HolderKey.serves self.key «public»
  if b
  then
    let r ← wire.Reader.new incoming
    let (r1, r2) ← sign.read_name r
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let (label, group, lane) := val
      let (r3, r4) ← wire.Reader.values r2 key.N1
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let (r5, r6) ← wire.Reader.values r4 key.N2
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r5
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue val2 =>
          let r7 ← wire.Reader.end r6
          let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r7
          match cf3 with
          | core.ops.control_flow.ControlFlow.Continue _ =>
            let r8 ←
              sign.Signer.at_stage self label group lane sign.Stage.Second
            let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r8
            match cf4 with
            | core.ops.control_flow.ControlFlow.Continue val3 =>
              let (o, self1) ← sign.Signer.take_attempt self val3
              let r9 ← core.option.Option.ok_or o wire.Abort.Step
              let cf5 ← core.result.Result.Insts.CoreOpsTry.branch r9
              match cf5 with
              | core.ops.control_flow.ControlFlow.Continue val4 =>
                let s := alloc.vec.Vec.deref val4.share.d_low
                let s1 := alloc.vec.Vec.deref val4.w1
                let s2 := alloc.vec.Vec.deref val1
                let s3 := alloc.vec.Vec.deref val2
                let v ← key.Public.ct0 «public» val4.c_hat
                let s4 := alloc.vec.Vec.deref v
                let passes ← public_test.test s s1 s2 s3 s4
                if passes
                then
                  let claim ← alloc.vec.CloneVec.clone core.clone.CloneU32 val1
                  let s5 := alloc.vec.Vec.deref val2
                  let claim1 ←
                    alloc.vec.Vec.extend_from_slice core.clone.CloneU32 claim
                      s5
                  let s6 := alloc.vec.Vec.deref claim1
                  let chain ← sign.next_link val4.chain s6
                  let signers ←
                    alloc.vec.CloneVec.clone core.clone.CloneU32
                      val4.share.signers
                  let me ← lift (UScalar.cast .U32 self1.key.me)
                  let s7 := alloc.vec.Vec.deref signers
                  let «at» ← hand_off.place_of s7 me
                  let i ← lift (UScalar.cast .Usize me)
                  let a ←
                    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                      (Array Std.U8 32#usize)) self1.key.holders i
                  let g ← sign.draw a chain me
                  let i1 := alloc.vec.Vec.len signers
                  let i2 ← 11#usize * i1
                  let i3 ← key.M_VALUES + i2
                  let values := alloc.vec.Vec.with_capacity Std.U32 i3
                  let i4 ← sign.AT_M
                  let i5 ← i4 + key.M_VALUES
                  let i6 ← sign.AT_M
                  let s8 ←
                    alloc.vec.Vec.index
                      (core.slice.index.SliceIndexRangeUsizeSlice Std.U32)
                      val4.share.values { start := i6, «end» := i5 }
                  let values1 ←
                    alloc.vec.Vec.extend_from_slice core.clone.CloneU32 values
                      s8
                  let hide ← sign.unlocking chain me g
                  let values2 ←
                    sign.Signer.round3_loop0
                      { start := 0#usize, «end» := key.M_VALUES } values1 hide
                  let _ ←
                    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize
                      (zeroize.Zeroize.Blanket
                      U32.Insts.ZeroizeDefaultIsZeroes) hide
                  let diff ← key.Public.public_part «public» val4.c_hat
                  let s9 := alloc.vec.Vec.deref val4.e
                  let s10 := alloc.vec.Vec.deref val1
                  let s11 := alloc.vec.Vec.deref val2
                  let v1 ← key.vector s9 s10 s11
                  let i7 := alloc.vec.Vec.len diff
                  let diff1 ←
                    sign.Signer.round3_loop1 { start := 0#usize, «end» := i7 }
                      diff v1
                  let s12 := alloc.vec.Vec.deref self1.key.k
                  let s13 := alloc.vec.Vec.deref diff1
                  let e ← key.inner s12 s13
                  let opening ← extension.Ext.plus g e
                  let _ ←
                    zeroize.Zeroize.Blanket.zeroize
                      (extension.Ext.Insts.ZeroizeDefaultIsZeroes 11#usize) g
                  let s14 := alloc.vec.Vec.deref signers
                  let lambda ← sign.weight_of s14 «at»
                  let i8 := alloc.vec.Vec.len signers
                  let values3 ←
                    sign.Signer.round3_loop2 { start := 0#usize, «end» := i8 }
                      self1.key.me self1.key.kid self1.key.s1 self1.key.sigma
                      self1.key.k self1.key.holders self1.key.helpers
                      self1.key.pin self1.nonces self1.issued self1.attempts
                      val4.share.values val4.c_hat signers «at» values2 opening
                      lambda
                  let s15 := alloc.vec.Vec.deref signers
                  let v2 ← sign.Signer.padded self1 s15 chain values3
                  ok (core.result.Result.Ok v2, self1)
                else ok (core.result.Result.Err wire.Abort.Failed, self1)
              | core.ops.control_flow.ControlFlow.Break residual =>
                let r10 ←
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                    (alloc.vec.Vec Std.U8) (core.convert.FromSame wire.Abort)
                    residual
                ok (r10, self1)
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r9 ←
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  (alloc.vec.Vec Std.U8) (core.convert.FromSame wire.Abort)
                  residual
              ok (r9, self)
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r8 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                (alloc.vec.Vec Std.U8) (core.convert.FromSame wire.Abort)
                residual
            ok (r8, self)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r7 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (alloc.vec.Vec Std.U8) (core.convert.FromSame wire.Abort)
              residual
          ok (r7, self)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r5 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec Std.U8) (core.convert.FromSame wire.Abort) residual
        ok (r5, self)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r3 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame wire.Abort) residual
      ok (r3, self)
  else ok (core.result.Result.Err wire.Abort.Rule, self)

end gyre_helped
