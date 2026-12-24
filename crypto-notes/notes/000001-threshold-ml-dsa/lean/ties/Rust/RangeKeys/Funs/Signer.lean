-- Written by code/translate.sh from the crate range-keys. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.RangeKeys.Types
import Rust.RangeKeys.Models
import Rust.RangeKeys.Ext
import Rust.RangeKeys.Funs.Echo
import Rust.RangeKeys.Funs.Lot
import Rust.RangeKeys.Funs.Shape
import Rust.RangeKeys.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace range_keys

variable [X : Ext]

/-- [range_keys::signer::{range_keys::signer::Nonce}::new]:
    Source: 'range-keys/src/signer.rs' -/
def _root_.range_keys.signer.Nonce.new
  (share1 : alloc.vec.Vec Std.U32) (openings : alloc.vec.Vec Std.U32)
  (digests : Array Std.U8 64#usize) (mark : Array Std.U8 32#usize) :
  Result signer.Nonce
  := do
  let a := Array.repeat 64#usize 0#u8
  let a1 := Array.repeat 64#usize 0#u8
  ok
    {
      stage := signer.Stage.Fresh,
      share := share1,
      openings,
      digests,
      mark,
      request := a,
      mu := a1,
      sum := (alloc.vec.Vec.new Std.U8)
    }

/-- [range_keys::signer::{impl core::ops::drop::Drop for range_keys::signer::Nonce}::drop]:
    Source: 'range-keys/src/signer.rs' -/
def _root_.range_keys.signer.Nonce.Insts.CoreOpsDropDrop.drop
  (self : signer.Nonce) : Result signer.Nonce := do
  let v ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes) self.share
  let v1 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes) self.openings
  ok { self with share := v, openings := v1 }

/-- [range_keys::signer::{impl core::ops::drop::Drop for range_keys::signer::Signer}::drop]:
    Source: 'range-keys/src/signer.rs' -/
def _root_.range_keys.signer.Signer.Insts.CoreOpsDropDrop.drop
  (self : signer.Signer) : Result signer.Signer := do
  let v ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize
      256#usize (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes))
      self.share
  ok { self with share := v }

/-- [range_keys::signer::{range_keys::signer::Signer}::new]: loop body 0:
    Source: 'range-keys/src/signer.rs' -/
@[rust_loop_body]
def _root_.range_keys.signer.Signer.new_loop.body
  (s1 : Slice Std.U32) (iter : core.ops.range.Range Std.Usize)
  (share1 : alloc.vec.Vec (Array Std.U32 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U32 256#usize))) (alloc.vec.Vec (Array Std.U32 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done share1)
  | some i =>
    let (a, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U32 256#usize)) share1 i
    let (s, to_slice_mut_back) ← lift (Array.to_slice_mut a)
    let i1 ← 256#usize * i
    let i2 ← 256#usize * i
    let i3 ← i2 + 256#usize
    let s2 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U32) s1 { start := i1, «end» := i3 }
    let s3 ← core.slice.Slice.copy_from_slice core.marker.CopyU32 s s2
    let a1 := to_slice_mut_back s3
    let share2 := index_mut_back a1
    ok (cont (iter1, share2))

/-- [range_keys::signer::{range_keys::signer::Signer}::new]: loop 0:
    Source: 'range-keys/src/signer.rs' -/
@[rust_loop]
def _root_.range_keys.signer.Signer.new_loop
  (iter : core.ops.range.Range Std.Usize) (s1 : Slice Std.U32)
  (share1 : alloc.vec.Vec (Array Std.U32 256#usize)) :
  Result (alloc.vec.Vec (Array Std.U32 256#usize))
  := do
  loop
    (fun (iter1, share2) => signer.Signer.new_loop.body s1 iter1 share2)
    (iter, share1)

/-- [range_keys::signer::{range_keys::signer::Signer}::new]:
    Source: 'range-keys/src/signer.rs' -/
def _root_.range_keys.signer.Signer.new
  (session : echo.Session) (plan : Array Std.U8 64#usize)
  (pk : alloc.vec.Vec Std.U8) (s1 : Slice Std.U32) (layout : lot.Layout)
  (nonces : alloc.vec.Vec signer.Nonce) :
  Result signer.Signer
  := do
  let a := Array.repeat 256#usize 0#u32
  let share1 ←
    alloc.vec.from_elem (core.clone.CloneArray 256#usize core.clone.CloneU32) a
      nilas.suite.L
  let share2 ←
    signer.Signer.new_loop { start := 0#usize, «end» := nilas.suite.L } s1
      share1
  let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut share2)
  let s2 ← mldsa.ring.vector_ntt s nilas.suite.L
  let s3 := alloc.vec.Vec.deref pk
  let tr ← nilas.challenge.key_hash s3
  let share3 := deref_mut_back s2
  let l ← nilas.ledger.Ledger.empty
  ok { session, plan, pk, tr, share := share3, layout, nonces, ledger := l }

/-- [range_keys::signer::{impl core::clone::Clone for range_keys::signer::Stage}::clone]:
    Source: 'range-keys/src/signer.rs' -/
def _root_.range_keys.signer.Stage.Insts.CoreCloneClone.clone
  (self : signer.Stage) : Result signer.Stage := do
  ok self

/-- Trait implementation: [range_keys::signer::{impl core::clone::Clone for range_keys::signer::Stage}]
    Source: 'range-keys/src/signer.rs' -/
@[reducible]
def _root_.range_keys.signer.Stage.Insts.CoreCloneClone : core.clone.Clone signer.Stage := {
  clone := signer.Stage.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [range_keys::signer::{impl core::marker::Copy for range_keys::signer::Stage}]
    Source: 'range-keys/src/signer.rs' -/
@[reducible]
def _root_.range_keys.signer.Stage.Insts.CoreMarkerCopy : core.marker.Copy signer.Stage := {
  cloneInst := signer.Stage.Insts.CoreCloneClone
}

/-- Trait implementation: [range_keys::signer::{impl core::marker::StructuralPartialEq for range_keys::signer::Stage}]
    Source: 'range-keys/src/signer.rs' -/
@[reducible]
def _root_.range_keys.signer.Stage.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq signer.Stage := {
}

/-- [range_keys::signer::{impl core::cmp::PartialEq<range_keys::signer::Stage> for range_keys::signer::Stage}::eq]:
    Source: 'range-keys/src/signer.rs' -/
def _root_.range_keys.signer.Stage.Insts.CoreCmpPartialEqStage.eq
  (self : signer.Stage) (other : signer.Stage) : Result Bool := do
  let self1 := read_discriminant self
  let other1 := read_discriminant other
  ok (self1 = other1)

/-- Trait implementation: [range_keys::signer::{impl core::cmp::PartialEq<range_keys::signer::Stage> for range_keys::signer::Stage}]
    Source: 'range-keys/src/signer.rs' -/
@[reducible]
impl_def signer.Stage.Insts.CoreCmpPartialEqStage : core.cmp.PartialEq
  signer.Stage signer.Stage := {
  eq := signer.Stage.Insts.CoreCmpPartialEqStage.eq
  ne := core.cmp.PartialEq.ne.trait_default
    signer.Stage.Insts.CoreCmpPartialEqStage
}

/-- [range_keys::signer::{impl core::cmp::Eq for range_keys::signer::Stage}::assert_fields_are_eq]:
    Source: 'range-keys/src/signer.rs' -/
def _root_.range_keys.signer.Stage.Insts.CoreCmpEq.assert_fields_are_eq
  (self : signer.Stage) : Result Unit := do
  ok ()

/-- Trait implementation: [range_keys::signer::{impl core::cmp::Eq for range_keys::signer::Stage}]
    Source: 'range-keys/src/signer.rs' -/
@[reducible]
def _root_.range_keys.signer.Stage.Insts.CoreCmpEq : core.cmp.Eq signer.Stage := {
  partialEqInst := signer.Stage.Insts.CoreCmpPartialEqStage
  assert_fields_are_eq := signer.Stage.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- Trait implementation: [range_keys::signer::{impl core::ops::drop::Drop for range_keys::signer::Nonce}]
    Source: 'range-keys/src/signer.rs' -/
@[reducible]
def _root_.range_keys.signer.Nonce.Insts.CoreOpsDropDrop : core.ops.drop.Drop signer.Nonce := {
  drop := signer.Nonce.Insts.CoreOpsDropDrop.drop
}

/-- Trait implementation: [range_keys::signer::{impl core::ops::drop::Drop for range_keys::signer::Signer}]
    Source: 'range-keys/src/signer.rs' -/
@[reducible]
def _root_.range_keys.signer.Signer.Insts.CoreOpsDropDrop : core.ops.drop.Drop signer.Signer := {
  drop := signer.Signer.Insts.CoreOpsDropDrop.drop
}

/-- [range_keys::signer::respond]: loop body 1:
    Source: 'range-keys/src/signer.rs' -/
@[rust_loop_body]
def _root_.range_keys.signer.respond_loop0_loop0.body
  (i : Std.Usize) (product : Array Std.U32 256#usize)
  (iter : core.ops.range.Range Std.Usize) (y : Slice Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U32))
    (Slice Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done y)
  | some j =>
    let i1 ← 256#usize * i
    let i2 ← i1 + j
    let i3 ← Slice.index_usize y i2
    let i4 ← Array.index_usize product j
    let i5 ← mldsa.ring.add i3 i4
    let i6 ← 256#usize * i
    let i7 ← i6 + j
    let s ← Slice.update y i7 i5
    ok (cont (iter1, s))

/-- [range_keys::signer::respond]: loop 1:
    Source: 'range-keys/src/signer.rs' -/
@[rust_loop]
def _root_.range_keys.signer.respond_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (y : Slice Std.U32) (i : Std.Usize)
  (product : Array Std.U32 256#usize) :
  Result (Slice Std.U32)
  := do
  loop
    (fun (iter1, y1) => signer.respond_loop0_loop0.body i product iter1 y1)
    (iter, y)

/-- [range_keys::signer::respond]: loop body 0:
    Source: 'range-keys/src/signer.rs' -/
@[rust_loop_body]
def _root_.range_keys.signer.respond_loop0.body
  (share1 : Slice (Array Std.U32 256#usize)) (hat : Array Std.U32 256#usize)
  (iter : core.ops.range.Range Std.Usize) (y : Slice Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U32))
    (Slice Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done y)
  | some i =>
    let a ← Slice.index_usize share1 i
    let product ← mldsa.ring.multiply_out hat a
    let y1 ←
      signer.respond_loop0_loop0 { start := 0#usize, «end» := 256#usize } y i
        product
    let _ ←
      Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes) product
    ok (cont (iter1, y1))

/-- [range_keys::signer::respond]: loop 0:
    Source: 'range-keys/src/signer.rs' -/
@[rust_loop]
def _root_.range_keys.signer.respond_loop0
  (iter : core.ops.range.Range Std.Usize) (y : Slice Std.U32)
  (share1 : Slice (Array Std.U32 256#usize)) (hat : Array Std.U32 256#usize) :
  Result (Slice Std.U32)
  := do
  loop
    (fun (iter1, y1) => signer.respond_loop0.body share1 hat iter1 y1)
    (iter, y)

/-- [range_keys::signer::respond]:
    Source: 'range-keys/src/signer.rs' -/
def _root_.range_keys.signer.respond
  (y : Slice Std.U32) (c : Array Std.U32 256#usize)
  (share1 : Slice (Array Std.U32 256#usize)) :
  Result (Slice Std.U32)
  := do
  let c1 ← mldsa.ring.ntt c
  signer.respond_loop0 { start := 0#usize, «end» := nilas.suite.L } y share1 c1

/-- [range_keys::signer::{range_keys::signer::Signer}::public_key]:
    Source: 'range-keys/src/signer.rs' -/
def _root_.range_keys.signer.Signer.public_key
  (self : signer.Signer) : Result (Slice Std.U8) := do
  ok (alloc.vec.Vec.deref self.pk)

/-- [range_keys::signer::{range_keys::signer::Signer}::name]:
    Source: 'range-keys/src/signer.rs' -/
def _root_.range_keys.signer.Signer.name
  (self : signer.Signer) :
  Result ((Array Std.U8 96#usize) × (Array Std.U8 64#usize))
  := do
  ok (self.session.group, self.plan)

/-- [range_keys::signer::{range_keys::signer::Signer}::terms]:
    Source: 'range-keys/src/signer.rs' -/
def _root_.range_keys.signer.Signer.terms
  (self : signer.Signer) : Result nilas.certificate.Terms := do
  ok self.session.terms

/-- [range_keys::signer::{range_keys::signer::Signer}::nonces]:
    Source: 'range-keys/src/signer.rs' -/
def _root_.range_keys.signer.Signer.impl.nonces (self : signer.Signer) : Result Std.Usize := do
  ok (alloc.vec.Vec.len self.nonces)

/-- [range_keys::signer::{range_keys::signer::Signer}::stage]:
    Source: 'range-keys/src/signer.rs' -/
def _root_.range_keys.signer.Signer.stage
  (self : signer.Signer) (v : Std.Usize) :
  Result (core.result.Result signer.Stage Abort)
  := do
  let i := alloc.vec.Vec.len self.nonces
  if v < i
  then
    let n ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice signer.Nonce)
        self.nonces v
    ok (core.result.Result.Ok n.stage)
  else ok (core.result.Result.Err Abort.Index)

/-- [range_keys::signer::{range_keys::signer::Signer}::echo]:
    Source: 'range-keys/src/signer.rs' -/
def _root_.range_keys.signer.Signer.echo
  (self : signer.Signer) (group : shape.Group) (request : Slice Std.U8)
  («at» : Std.Usize) (ctx : Slice Std.U8) (message : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) Abort) × signer.Signer)
  := do
  let r ← echo.Session.on self.session group
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let r1 ← wire.index request
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let i := Slice.len request
      let i1 ← shape.Group.nonce_body_len group
      let i2 ← 4#usize + i1
      if i != i2
      then ok (core.result.Result.Err Abort.Malformed, self)
      else
        if val != «at»
        then ok (core.result.Result.Err Abort.Index, self)
        else
          let r2 ← signer.Signer.stage self val
          let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
          match cf2 with
          | core.ops.control_flow.ControlFlow.Continue val1 =>
            let s ←
              core.slice.index.Slice.index
                (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) request
                { start := 4#usize }
            let a ← label.mark s
            let s1 ← lift (Array.to_slice a)
            let n ←
              alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                signer.Nonce) self.nonces val
            let s2 ← lift (Array.to_slice n.mark)
            let b ← wire.equal s1 s2
            if b
            then
              let o ← nilas.challenge.message_hash self.tr ctx message
              match o with
              | none => ok (core.result.Result.Err Abort.Malformed, self)
              | some mu =>
                let digest ← label.request self.plan mu request
                let b1 ←
                  signer.Stage.Insts.CoreCmpPartialEqStage.eq val1
                    signer.Stage.Fresh
                if b1
                then
                  let (n1, index_mut_back) ←
                    alloc.vec.Vec.index_mut
                      (core.slice.index.SliceIndexUsizeSlice signer.Nonce)
                      self.nonces val
                  let v :=
                    index_mut_back { n1 with stage := signer.Stage.Echoed }
                  let (n2, index_mut_back1) ←
                    alloc.vec.Vec.index_mut
                      (core.slice.index.SliceIndexUsizeSlice signer.Nonce) v
                      val
                  let v1 := index_mut_back1 { n2 with request := digest }
                  let (n3, index_mut_back2) ←
                    alloc.vec.Vec.index_mut
                      (core.slice.index.SliceIndexUsizeSlice signer.Nonce) v1
                      val
                  let s3 ←
                    core.slice.index.Slice.index
                      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)
                      request { start := 4#usize }
                  let v2 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s3
                  let v3 := index_mut_back2 { n3 with mu }
                  let (n4, index_mut_back3) ←
                    alloc.vec.Vec.index_mut
                      (core.slice.index.SliceIndexUsizeSlice signer.Nonce) v3
                      val
                  let v4 ← echo.Links.echo self.session.links digest
                  let v5 := index_mut_back3 { n4 with sum := v2 }
                  ok (core.result.Result.Ok v4, { self with nonces := v5 })
                else
                  let s3 ← lift (Array.to_slice digest)
                  let n1 ←
                    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                      signer.Nonce) self.nonces val
                  let s4 ← lift (Array.to_slice n1.request)
                  let b2 ← wire.equal s3 s4
                  if b2
                  then
                    let v ← echo.Links.echo self.session.links digest
                    ok (core.result.Result.Ok v, self)
                  else ok (core.result.Result.Err Abort.Index, self)
            else ok (core.result.Result.Err Abort.Sum, self)
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r3 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
            ok (r3, self)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
      ok (r2, self)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
    ok (r1, self)

/-- [range_keys::signer::{range_keys::signer::Signer}::hold]:
    Source: 'range-keys/src/signer.rs' -/
def _root_.range_keys.signer.Signer.hold
  (self : signer.Signer) (group : shape.Group) (v : Std.Usize)
  (tags : Slice Std.U8) :
  Result ((core.result.Result Unit Abort) × signer.Signer)
  := do
  let r ← signer.Signer.stage self v
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let b ← signer.Stage.Insts.CoreCmpPartialEqStage.eq val signer.Stage.Fresh
    if b
    then ok (core.result.Result.Err Abort.Index, self)
    else
      let b1 ←
        signer.Stage.Insts.CoreCmpPartialEqStage.eq val signer.Stage.Echoed
      if b1
      then
        let n ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            signer.Nonce) self.nonces v
        let r1 ← echo.Links.hold self.session.links group n.request tags
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          let (n1, index_mut_back) ←
            alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
              signer.Nonce) self.nonces v
          let v1 := index_mut_back { n1 with stage := signer.Stage.Held }
          ok (core.result.Result.Ok (), { self with nonces := v1 })
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r2 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              Unit (core.convert.FromSame Abort) residual
          ok (r2, self)
      else ok (core.result.Result.Ok (), self)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame Abort) residual
    ok (r1, self)

/-- [range_keys::signer::{range_keys::signer::Signer}::open]:
    Source: 'range-keys/src/signer.rs' -/
def _root_.range_keys.signer.Signer.open
  (self : signer.Signer) (group : shape.Group) (request : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) Abort) × signer.Signer)
  := do
  let r ← echo.Session.on self.session group
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let r1 ← wire.index request
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let s ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) request
          { start := 4#usize }
      let (r2, self1) ← signer.Signer.hold self group val s
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let n ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            signer.Nonce) self1.nonces val
        let s1 := alloc.vec.Vec.deref n.openings
        let reply ← wire.put_values (alloc.vec.Vec.new Std.U8) s1
        ok (core.result.Result.Ok reply, self1)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
        ok (r3, self1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
      ok (r2, self)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
    ok (r1, self)

/-- [range_keys::signer::{range_keys::signer::Signer}::charge]:
    Source: 'range-keys/src/signer.rs' -/
def _root_.range_keys.signer.Signer.charge
  (self : signer.Signer) (group : shape.Group) (v : Std.Usize)
  (openings : Slice Std.U8) :
  Result ((core.result.Result Unit Abort) × signer.Signer)
  := do
  let n ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice signer.Nonce)
      self.nonces v
  let s := alloc.vec.Vec.deref n.sum
  let sum ← nilas.vector.get_vector s 0#usize group.row.w_bits
  let (digests, rounded) ←
    lot.Layout.open self.layout self.session.sid v openings sum
      group.row.w_bits
  let b ← wire.seeds_fit openings
  if b
  then
    let s1 := alloc.vec.Vec.deref digests
    let a ← label.group s1
    let s2 ← lift (Array.to_slice a)
    let n1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice signer.Nonce)
        self.nonces v
    let s3 ← lift (Array.to_slice n1.digests)
    let b1 ← wire.equal s2 s3
    if b1
    then
      let w ← nilas.vector.dec_vector rounded group.row.w_bits
      let n2 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          signer.Nonce) self.nonces v
      let found ←
        nilas.challenge.Challenge.new w group.basis.column group.row.radius
          n2.mu
      let (b2, l) ←
        nilas.ledger.Ledger.spend self.ledger found.c 0#u32 group.row.budget
      if b2
      then
        let (n3, index_mut_back) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
            signer.Nonce) self.nonces v
        let (s4, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut n3.share)
        let s5 := alloc.vec.Vec.deref self.share
        let s6 ← signer.respond s4 found.c s5
        let v1 := deref_mut_back s6
        let v2 := index_mut_back { n3 with share := v1 }
        let (n4, index_mut_back1) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
            signer.Nonce) v2 v
        let v3 := index_mut_back1 { n4 with stage := signer.Stage.Charged }
        let (n5, index_mut_back2) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
            signer.Nonce) v3 v
        let v4 := index_mut_back2 { n5 with sum := (alloc.vec.Vec.new Std.U8) }
        ok (core.result.Result.Ok (), { self with nonces := v4, ledger := l })
      else ok (core.result.Result.Err Abort.Budget, { self with ledger := l })
    else ok (core.result.Result.Err Abort.Opening, self)
  else ok (core.result.Result.Err Abort.Opening, self)

/-- [range_keys::signer::{range_keys::signer::Signer}::unknown_below]: loop body 0:
    Source: 'range-keys/src/signer.rs' -/
@[rust_loop_body]
def _root_.range_keys.signer.Signer.unknown_below_loop.body
  (self : signer.Signer) (iter : core.ops.range.Range Std.Usize)
  (count : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64) Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done count)
  | some u =>
    let n ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice signer.Nonce)
        self.nonces u
    let b ←
      core.cmp.PartialEq.ne.trait_default
        signer.Stage.Insts.CoreCmpPartialEqStage n.stage signer.Stage.Charged
    if b
    then let count1 ← count + 1#u64
         ok (cont (iter1, count1))
    else ok (cont (iter1, count))

/-- [range_keys::signer::{range_keys::signer::Signer}::unknown_below]: loop 0:
    Source: 'range-keys/src/signer.rs' -/
@[rust_loop]
def _root_.range_keys.signer.Signer.unknown_below_loop
  (iter : core.ops.range.Range Std.Usize) (self : signer.Signer)
  (count : Std.U64) :
  Result Std.U64
  := do
  loop
    (fun (iter1, count1) => signer.Signer.unknown_below_loop.body self iter1
      count1)
    (iter, count)

/-- [range_keys::signer::{range_keys::signer::Signer}::unknown_below]:
    Source: 'range-keys/src/signer.rs' -/
@[reducible]
def _root_.range_keys.signer.Signer.unknown_below
  (self : signer.Signer) (v : Std.Usize) : Result Std.U64 := do
  signer.Signer.unknown_below_loop { start := 0#usize, «end» := v } self 0#u64

/-- [range_keys::signer::{range_keys::signer::Signer}::answer]:
    Source: 'range-keys/src/signer.rs' -/
def _root_.range_keys.signer.Signer.answer
  (self : signer.Signer) (group : shape.Group) (request : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) Abort) × signer.Signer)
  := do
  let r ← echo.Session.on self.session group
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let r1 ← wire.index request
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let i ← group.f + 1#usize
      let i1 ← shape.SEED_LEN
      let i2 ← i1 * i
      let «end» ← 5#usize + i2
      let i3 := Slice.len request
      if i3 != «end»
      then
        let i4 := Slice.len request
        let i5 ← shape.TAG_LEN * group.n
        let i6 ← «end» + i5
        if i4 != i6
        then ok (core.result.Result.Err Abort.Malformed, self)
        else
          let i7 ← Slice.index_usize request 4#usize
          if i7 > 1#u8
          then ok (core.result.Result.Err Abort.Malformed, self)
          else
            let s ←
              core.slice.index.Slice.index
                (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) request
                { start := «end» }
            let (r2, self1) ← signer.Signer.hold self group val s
            let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
            match cf2 with
            | core.ops.control_flow.ControlFlow.Continue _ =>
              let n ←
                alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                  signer.Nonce) self1.nonces val
              let b ←
                signer.Stage.Insts.CoreCmpPartialEqStage.eq n.stage
                  signer.Stage.Held
              if b
              then
                let s1 ←
                  core.slice.index.Slice.index
                    (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) request
                    { start := 5#usize, «end» }
                let (r3, self2) ← signer.Signer.charge self1 group val s1
                let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
                match cf3 with
                | core.ops.control_flow.ControlFlow.Continue _ =>
                  let i8 ← Slice.index_usize request 4#usize
                  if i8 = 1#u8
                  then
                    let i9 ← signer.Signer.unknown_below self2 val
                    let i10 ← nilas.suite.WORST * i9
                    let i11 ←
                      nilas.ledger.Ledger.headroom self2.ledger
                        group.row.budget
                    let i12 ← lift (UScalar.cast .U64 i11)
                    if i10 > i12
                    then ok (core.result.Result.Err Abort.Budget, self2)
                    else
                      let n1 ←
                        alloc.vec.Vec.index
                          (core.slice.index.SliceIndexUsizeSlice signer.Nonce)
                          self2.nonces val
                      let s2 := alloc.vec.Vec.deref n1.share
                      let reply ← wire.put_values (alloc.vec.Vec.new Std.U8) s2
                      ok (core.result.Result.Ok reply, self2)
                  else
                    ok (core.result.Result.Ok (alloc.vec.Vec.new Std.U8),
                      self2)
                | core.ops.control_flow.ControlFlow.Break residual =>
                  let r4 ←
                    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                      (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort)
                      residual
                  ok (r4, self2)
              else
                let i8 ← Slice.index_usize request 4#usize
                if i8 = 1#u8
                then
                  let i9 ← signer.Signer.unknown_below self1 val
                  let i10 ← nilas.suite.WORST * i9
                  let i11 ←
                    nilas.ledger.Ledger.headroom self1.ledger group.row.budget
                  let i12 ← lift (UScalar.cast .U64 i11)
                  if i10 > i12
                  then ok (core.result.Result.Err Abort.Budget, self1)
                  else
                    let n1 ←
                      alloc.vec.Vec.index
                        (core.slice.index.SliceIndexUsizeSlice signer.Nonce)
                        self1.nonces val
                    let s1 := alloc.vec.Vec.deref n1.share
                    let reply ← wire.put_values (alloc.vec.Vec.new Std.U8) s1
                    ok (core.result.Result.Ok reply, self1)
                else
                  ok (core.result.Result.Ok (alloc.vec.Vec.new Std.U8), self1)
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r3 ←
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
              ok (r3, self1)
      else
        let i4 ← Slice.index_usize request 4#usize
        if i4 > 1#u8
        then ok (core.result.Result.Err Abort.Malformed, self)
        else
          let s ←
            core.slice.index.Slice.index
              (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) request
              { start := «end» }
          let (r2, self1) ← signer.Signer.hold self group val s
          let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
          match cf2 with
          | core.ops.control_flow.ControlFlow.Continue _ =>
            let n ←
              alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                signer.Nonce) self1.nonces val
            let b ←
              signer.Stage.Insts.CoreCmpPartialEqStage.eq n.stage
                signer.Stage.Held
            if b
            then
              let s1 ←
                core.slice.index.Slice.index
                  (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) request
                  { start := 5#usize, «end» }
              let (r3, self2) ← signer.Signer.charge self1 group val s1
              let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
              match cf3 with
              | core.ops.control_flow.ControlFlow.Continue _ =>
                let i5 ← Slice.index_usize request 4#usize
                if i5 = 1#u8
                then
                  let i6 ← signer.Signer.unknown_below self2 val
                  let i7 ← nilas.suite.WORST * i6
                  let i8 ←
                    nilas.ledger.Ledger.headroom self2.ledger group.row.budget
                  let i9 ← lift (UScalar.cast .U64 i8)
                  if i7 > i9
                  then ok (core.result.Result.Err Abort.Budget, self2)
                  else
                    let n1 ←
                      alloc.vec.Vec.index
                        (core.slice.index.SliceIndexUsizeSlice signer.Nonce)
                        self2.nonces val
                    let s2 := alloc.vec.Vec.deref n1.share
                    let reply ← wire.put_values (alloc.vec.Vec.new Std.U8) s2
                    ok (core.result.Result.Ok reply, self2)
                else
                  ok (core.result.Result.Ok (alloc.vec.Vec.new Std.U8), self2)
              | core.ops.control_flow.ControlFlow.Break residual =>
                let r4 ←
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                    (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort)
                    residual
                ok (r4, self2)
            else
              let i5 ← Slice.index_usize request 4#usize
              if i5 = 1#u8
              then
                let i6 ← signer.Signer.unknown_below self1 val
                let i7 ← nilas.suite.WORST * i6
                let i8 ←
                  nilas.ledger.Ledger.headroom self1.ledger group.row.budget
                let i9 ← lift (UScalar.cast .U64 i8)
                if i7 > i9
                then ok (core.result.Result.Err Abort.Budget, self1)
                else
                  let n1 ←
                    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                      signer.Nonce) self1.nonces val
                  let s1 := alloc.vec.Vec.deref n1.share
                  let reply ← wire.put_values (alloc.vec.Vec.new Std.U8) s1
                  ok (core.result.Result.Ok reply, self1)
              else ok (core.result.Result.Ok (alloc.vec.Vec.new Std.U8), self1)
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r3 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
            ok (r3, self1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
      ok (r2, self)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
    ok (r1, self)

/-- [range_keys::signer::{range_keys::signer::Signer}::forget]:
    Source: 'range-keys/src/signer.rs' -/
def _root_.range_keys.signer.Signer.forget
  (self : signer.Signer) (v : Std.Usize) : Result signer.Signer := do
  let i := alloc.vec.Vec.len self.nonces
  if v < i
  then
    let n ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice signer.Nonce)
        self.nonces v
    let b ←
      signer.Stage.Insts.CoreCmpPartialEqStage.eq n.stage signer.Stage.Charged
    if b
    then
      let (n1, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          signer.Nonce) self.nonces v
      let v1 ←
        alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
          U32.Insts.ZeroizeDefaultIsZeroes) n1.share
      let v2 := index_mut_back { n1 with share := v1 }
      ok { self with nonces := v2 }
    else ok self
  else ok self

end range_keys
