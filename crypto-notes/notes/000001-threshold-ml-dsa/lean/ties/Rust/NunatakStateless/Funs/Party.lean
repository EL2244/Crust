-- Written by code/translate.sh from the crate nunatak-stateless. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.NunatakStateless.Types
import Rust.NunatakStateless.Ext
import Rust.NunatakStateless.Funs.Adder
import Rust.NunatakStateless.Funs.AllocSrcVecMod
import Rust.NunatakStateless.Funs.Check
import Rust.NunatakStateless.Funs.Code
import Rust.NunatakStateless.Funs.CoreSrcArrayEquality
import Rust.NunatakStateless.Funs.CoreSrcOption
import Rust.NunatakStateless.Funs.Keys
import Rust.NunatakStateless.Funs.Link
import Rust.NunatakStateless.Funs.Params
import Rust.NunatakStateless.Funs.Pieces
import Rust.NunatakStateless.Funs.Sign
import Rust.NunatakStateless.Funs.Tags
import Rust.NunatakStateless.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace nunatak_stateless

variable [X : Ext]

/-- [nunatak_stateless::party::WIDE]
    Source: 'nunatak-stateless/src/party.rs' -/
@[global_simps, irreducible] def _root_.nunatak_stateless.party.WIDE : Std.U32 := 23#u32

/-- [nunatak_stateless::party::LOW_ENTRY]
    Source: 'nunatak-stateless/src/party.rs' -/
@[global_simps, irreducible]
def _root_.nunatak_stateless.party.LOW_ENTRY : Result Std.Usize := do
  let i ← 2#usize + 4416#usize
  let i1 ← nunatak.tags.TAG_BYTES
  i + i1

/-- [nunatak_stateless::party::HIGH_ENTRY]
    Source: 'nunatak-stateless/src/party.rs' -/
@[global_simps, irreducible] def _root_.nunatak_stateless.party.HIGH_ENTRY : Std.Usize := 5472#usize

/-- [nunatak_stateless::party::COINS_ROOM]
    Source: 'nunatak-stateless/src/party.rs' -/
@[global_simps, irreducible] def _root_.nunatak_stateless.party.COINS_ROOM : Std.Usize := 360#usize

/-- [nunatak_stateless::party::STACK]
    Source: 'nunatak-stateless/src/party.rs' -/
@[global_simps, irreducible]
def _root_.nunatak_stateless.party.STACK : Result Std.Usize := 1#usize <<< 17#i32

/-- [nunatak_stateless::party::{nunatak_stateless::party::Party}::new]:
    Source: 'nunatak-stateless/src/party.rs' -/
def _root_.nunatak_stateless.party.Party.new (keys1 : keys.Keys) : Result party.Party := do
  ok { keys := keys1, cache := none }

/-- [nunatak_stateless::party::{nunatak_stateless::party::Party}::decode]:
    Source: 'nunatak-stateless/src/party.rs' -/
def _root_.nunatak_stateless.party.Party.decode
  (bytes1 : Slice Std.U8) : Result (core.result.Result party.Party Abort) := do
  let r ← keys.Keys.decode bytes1
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let p ← party.Party.new val
    ok (core.result.Result.Ok p)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      party.Party (core.convert.FromSame Abort) residual

/-- [nunatak_stateless::party::{nunatak_stateless::party::Party}::keys]:
    Source: 'nunatak-stateless/src/party.rs' -/
def _root_.nunatak_stateless.party.Party.impl.keys (self : party.Party) : Result keys.Keys := do
  ok self.keys

/-- [nunatak_stateless::party::{nunatak_stateless::party::Party}::stop_notice]: loop body 0:
    Source: 'nunatak-stateless/src/party.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.party.Party.stop_notice_loop.body
  (i : Std.Usize) (a : Array (Array Std.U8 32#usize) 4#usize)
  (a1 : Array Bool 4#usize) (notice : alloc.vec.Vec Std.U8)
  (iter : core.ops.range.Range Std.Usize)
  (out : Array (Array Std.U8 32#usize) 4#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U8
    32#usize) 4#usize)) (Array (Array Std.U8 32#usize) 4#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some x =>
    if x != i
    then
      let b ← Array.index_usize a1 x
      if b
      then ok (cont (iter1, out))
      else
        let a2 ← Array.index_usize a x
        let s ←
          lift (Array.to_slice
            (Array.make 4#usize [ 115#u8, 116#u8, 111#u8, 112#u8 ]))
        let s1 := alloc.vec.Vec.deref notice
        let a3 ← oracle.mac a2 s s1
        let a4 ← Array.update out x a3
        ok (cont (iter1, a4))
    else ok (cont (iter1, out))

/-- [nunatak_stateless::party::{nunatak_stateless::party::Party}::stop_notice]: loop 0:
    Source: 'nunatak-stateless/src/party.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.party.Party.stop_notice_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (a : Array (Array Std.U8 32#usize) 4#usize) (a1 : Array Bool 4#usize)
  (out : Array (Array Std.U8 32#usize) 4#usize) (notice : alloc.vec.Vec Std.U8)
  :
  Result (Array (Array Std.U8 32#usize) 4#usize)
  := do
  loop
    (fun (iter1, out1) => party.Party.stop_notice_loop.body i a a1 notice iter1
      out1)
    (iter, out)

/-- [nunatak_stateless::party::{nunatak_stateless::party::Party}::stop_notice]:
    Source: 'nunatak-stateless/src/party.rs' -/
def _root_.nunatak_stateless.party.Party.stop_notice
  (self : party.Party) (request : Slice Std.U8) (reason : Abort) :
  Result (Array (Array Std.U8 32#usize) 4#usize)
  := do
  let a := Array.repeat 32#usize 0#u8
  let out := Array.repeat 4#usize a
  let s ← lift (Array.to_slice self.keys.kd)
  let input ← code.fixed (alloc.vec.Vec.new Std.U8) s
  let input1 ← code.string input request
  let s1 ←
    lift (Array.to_slice
      (Array.make 7#usize [
        114#u8, 101#u8, 113#u8, 117#u8, 101#u8, 115#u8, 116#u8
        ]))
  let s2 := alloc.vec.Vec.deref input1
  let digest ← oracle.view s1 s2
  let s3 ← lift (Array.to_slice digest)
  let notice ← code.fixed (alloc.vec.Vec.new Std.U8) s3
  let i ← lift (UScalar.cast .U32 self.keys.me)
  let notice1 ← code.number notice i
  let reason1 := read_discriminant reason
  let i1 ← lift (IScalar.hcast .U32 reason1)
  let notice2 ← code.number notice1 i1
  party.Party.stop_notice_loop { start := 0#usize, «end» := params.PARTIES }
    self.keys.me self.keys.pair self.keys.lacks out notice2

/-- [nunatak_stateless::party::{nunatak_stateless::party::Party}::forget]:
    Source: 'nunatak-stateless/src/party.rs' -/
def _root_.nunatak_stateless.party.Party.forget (self : party.Party) : Result party.Party := do
  ok { self with cache := none }

/-- [nunatak_stateless::party::masks_fit]: loop body 0:
    Source: 'nunatak-stateless/src/party.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.party.masks_fit_loop.body
  (m : Slice Std.U32) (iter : core.ops.range.Range Std.Usize) (fit : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done fit)
  | some c =>
    let i ← Slice.index_usize m c
    if i >= params.MASK_VALUES
    then ok (cont (iter1, false))
    else ok (cont (iter1, fit))

/-- [nunatak_stateless::party::masks_fit]: loop 0:
    Source: 'nunatak-stateless/src/party.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.party.masks_fit_loop
  (iter : core.ops.range.Range Std.Usize) (m : Slice Std.U32) (fit : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, fit1) => party.masks_fit_loop.body m iter1 fit1)
    (iter, fit)

/-- [nunatak_stateless::party::masks_fit]:
    Source: 'nunatak-stateless/src/party.rs' -/
@[reducible]
def _root_.nunatak_stateless.party.masks_fit (m : Slice Std.U32) : Result Bool := do
  party.masks_fit_loop { start := 0#usize, «end» := params.NONCE_LEN } m true

/-- [nunatak_stateless::party::put_held]: loop body 0:
    Source: 'nunatak-stateless/src/party.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.party.put_held_loop.body
  (j : Std.Usize) (dither : Slice Std.U8) (mask : Slice Std.I32)
  (iter : core.ops.range.Range Std.Usize) (dithers : Slice Std.U32)
  (masks : Slice Std.I32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U32) ×
    (Slice Std.I32)) ((Slice Std.U32) × (Slice Std.I32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (dithers, masks))
  | some c =>
    let i ← Slice.index_usize dither c
    let i1 ← j * params.NONCE_LEN
    let i2 ← i1 + c
    let i3 ← lift (UScalar.cast .U32 i)
    let s ← Slice.update dithers i2 i3
    let i4 ← Slice.index_usize mask c
    let i5 ← j * params.NONCE_LEN
    let i6 ← i5 + c
    let s1 ← Slice.update masks i6 i4
    ok (cont (iter1, s, s1))

/-- [nunatak_stateless::party::put_held]: loop 0:
    Source: 'nunatak-stateless/src/party.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.party.put_held_loop
  (iter : core.ops.range.Range Std.Usize) (j : Std.Usize)
  (dither : Slice Std.U8) (mask : Slice Std.I32) (dithers : Slice Std.U32)
  (masks : Slice Std.I32) :
  Result ((Slice Std.U32) × (Slice Std.I32))
  := do
  loop
    (fun (iter1, dithers1, masks1) => party.put_held_loop.body j dither mask
      iter1 dithers1 masks1)
    (iter, dithers, masks)

/-- [nunatak_stateless::party::put_held]:
    Source: 'nunatak-stateless/src/party.rs' -/
@[reducible]
def _root_.nunatak_stateless.party.put_held
  (j : Std.Usize) (dither : Slice Std.U8) (mask : Slice Std.I32)
  (dithers : Slice Std.U32) (masks : Slice Std.I32) :
  Result ((Slice Std.U32) × (Slice Std.I32))
  := do
  party.put_held_loop { start := 0#usize, «end» := params.NONCE_LEN } j dither
    mask dithers masks

/-- [nunatak_stateless::party::put_released]: loop body 0:
    Source: 'nunatak-stateless/src/party.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.party.put_released_loop.body
  (j : Std.Usize) (u : Slice Std.U32) (m : Slice Std.U32)
  (iter : core.ops.range.Range Std.Usize) (dithers : Slice Std.U32)
  (masks : Slice Std.I32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U32) ×
    (Slice Std.I32)) ((Slice Std.U32) × (Slice Std.I32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (dithers, masks))
  | some c =>
    let i ← Slice.index_usize m c
    let i1 ← lift (UScalar.hcast .I32 i)
    let mask ← i1 + params.MASK_LOW
    let i2 ← Slice.index_usize u c
    let i3 ← j * params.NONCE_LEN
    let i4 ← i3 + c
    let s ← Slice.update dithers i4 i2
    let i5 ← j * params.NONCE_LEN
    let i6 ← i5 + c
    let s1 ← Slice.update masks i6 mask
    ok (cont (iter1, s, s1))

/-- [nunatak_stateless::party::put_released]: loop 0:
    Source: 'nunatak-stateless/src/party.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.party.put_released_loop
  (iter : core.ops.range.Range Std.Usize) (j : Std.Usize) (u : Slice Std.U32)
  (m : Slice Std.U32) (dithers : Slice Std.U32) (masks : Slice Std.I32) :
  Result ((Slice Std.U32) × (Slice Std.I32))
  := do
  loop
    (fun (iter1, dithers1, masks1) => party.put_released_loop.body j u m iter1
      dithers1 masks1)
    (iter, dithers, masks)

/-- [nunatak_stateless::party::put_released]:
    Source: 'nunatak-stateless/src/party.rs' -/
@[reducible]
def _root_.nunatak_stateless.party.put_released
  (j : Std.Usize) (u : Slice Std.U32) (m : Slice Std.U32)
  (dithers : Slice Std.U32) (masks : Slice Std.I32) :
  Result ((Slice Std.U32) × (Slice Std.I32))
  := do
  party.put_released_loop { start := 0#usize, «end» := params.NONCE_LEN } j u m
    dithers masks

/-- [nunatak_stateless::party::{nunatak_stateless::party::Run}::four_pieces]: loop body 0:
    Source: 'nunatak-stateless/src/party.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.party.Run.four_pieces_loop.body
  (i : Std.Usize) (a : Array Std.U8 64#usize)
  (v : alloc.vec.Vec party.NonceHeld) (keys1 : keys.Keys) (u : Slice Std.U32)
  (m : Slice Std.U32) (nu : Std.U32) (a1 : Std.U32) (k : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (dithers : alloc.vec.Vec Std.U32)
  (masks : alloc.vec.Vec Std.I32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32) × (alloc.vec.Vec Std.I32)) ((alloc.vec.Vec Std.U32) ×
    (alloc.vec.Vec Std.I32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (dithers, masks))
  | some j =>
    if j = i
    then
      let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut dithers)
      let (s1, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut masks)
      let (s2, s3) ← party.put_released j u m s s1
      let masks1 := deref_mut_back1 s3
      let dithers1 := deref_mut_back s2
      ok (cont (iter1, dithers1, masks1))
    else
      let a2 ← Array.index_usize keys1.seeds j
      let mj ← pieces.Masks.expand a2 keys1.kd a nu a1
      let nh ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          party.NonceHeld) v k
      let v1 ← Array.index_usize nh.dither j
      let s := alloc.vec.Vec.deref v1
      let s1 := alloc.vec.Vec.deref mj.mask
      let (s2, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut dithers)
      let (s3, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut masks)
      let (s4, s5) ← party.put_held j s s1 s2 s3
      let masks1 := deref_mut_back1 s5
      let dithers1 := deref_mut_back s4
      ok (cont (iter1, dithers1, masks1))

/-- [nunatak_stateless::party::{nunatak_stateless::party::Run}::four_pieces]: loop 0:
    Source: 'nunatak-stateless/src/party.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.party.Run.four_pieces_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (a : Array Std.U8 64#usize) (v : alloc.vec.Vec party.NonceHeld)
  (keys1 : keys.Keys) (u : Slice Std.U32) (m : Slice Std.U32) (nu : Std.U32)
  (a1 : Std.U32) (k : Std.Usize) (dithers : alloc.vec.Vec Std.U32)
  (masks : alloc.vec.Vec Std.I32) :
  Result ((alloc.vec.Vec Std.U32) × (alloc.vec.Vec Std.I32))
  := do
  loop
    (fun (iter1, dithers1, masks1) => party.Run.four_pieces_loop.body i a v
      keys1 u m nu a1 k iter1 dithers1 masks1)
    (iter, dithers, masks)

/-- [nunatak_stateless::party::{nunatak_stateless::party::Run}::four_pieces]:
    Source: 'nunatak-stateless/src/party.rs' -/
def _root_.nunatak_stateless.party.Run.four_pieces
  (self : party.Run) (keys1 : keys.Keys) (i : Std.Usize) (u : Slice Std.U32)
  (m : Slice Std.U32) :
  Result ((alloc.vec.Vec Std.U32) × (alloc.vec.Vec Std.I32))
  := do
  let a ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice party.Attempt)
      self.attempts i
  let a1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice party.Attempt)
      self.attempts i
  let a2 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice party.Attempt)
      self.attempts i
  let i1 ← params.PARTIES * params.NONCE_LEN
  let dithers ← alloc.vec.from_elem core.clone.CloneU32 0#u32 i1
  let i2 ← params.PARTIES * params.NONCE_LEN
  let masks ← alloc.vec.from_elem core.clone.CloneI32 0#i32 i2
  party.Run.four_pieces_loop { start := 0#usize, «end» := params.PARTIES }
    self.me self.mu self.nonces keys1 u m a.nu a1.a a2.nonce dithers masks

/-- [nunatak_stateless::party::{nunatak_stateless::party::Run}::other]:
    Source: 'nunatak-stateless/src/party.rs' -/
def _root_.nunatak_stateless.party.Run.other (self : party.Run) : Result (Std.Usize × Std.Usize) := do
  let b ← adder.Role.Insts.CoreCmpPartialEqRole.eq self.role adder.Role.First
  if b
  then let i ← Array.index_usize self.parties 2#usize
       ok (i, 2#usize)
  else let i ← Array.index_usize self.parties 1#usize
       ok (i, 1#usize)

/-- [nunatak_stateless::party::plus]: loop body 0:
    Source: 'nunatak-stateless/src/party.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.party.plus_loop.body
  (a : Slice Std.U32) (b : Slice Std.U32)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Slice.index_usize a i
    let i2 ← Slice.index_usize b i
    let i3 ← mldsa.ring.add i1 i2
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
        out i
    let out1 := index_mut_back i3
    ok (cont (iter1, out1))

/-- [nunatak_stateless::party::plus]: loop 0:
    Source: 'nunatak-stateless/src/party.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.party.plus_loop
  (iter : core.ops.range.Range Std.Usize) (a : Slice Std.U32)
  (b : Slice Std.U32) (out : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1) => party.plus_loop.body a b iter1 out1)
    (iter, out)

/-- [nunatak_stateless::party::plus]:
    Source: 'nunatak-stateless/src/party.rs' -/
def _root_.nunatak_stateless.party.plus
  (a : Slice Std.U32) (b : Slice Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  let i := Slice.len a
  let out ← alloc.vec.from_elem core.clone.CloneU32 0#u32 i
  let i1 := Slice.len a
  party.plus_loop { start := 0#usize, «end» := i1 } a b out

/-- [nunatak_stateless::party::with_product]: loop body 0:
    Source: 'nunatak-stateless/src/party.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.party.with_product_loop.body
  (xi : Slice Std.U32) (product : Slice Std.U32) (f : Std.U32)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Slice.index_usize xi i
    let i2 ← Slice.index_usize product i
    let i3 ← mldsa.ring.mul f i2
    let i4 ← mldsa.ring.add i1 i3
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
        out i
    let out1 := index_mut_back i4
    ok (cont (iter1, out1))

/-- [nunatak_stateless::party::with_product]: loop 0:
    Source: 'nunatak-stateless/src/party.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.party.with_product_loop
  (iter : core.ops.range.Range Std.Usize) (xi : Slice Std.U32)
  (product : Slice Std.U32) (f : Std.U32) (out : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1) => party.with_product_loop.body xi product f iter1 out1)
    (iter, out)

/-- [nunatak_stateless::party::with_product]:
    Source: 'nunatak-stateless/src/party.rs' -/
def _root_.nunatak_stateless.party.with_product
  (xi : Slice Std.U32) (product : Slice Std.U32) (f : Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  let i := Slice.len xi
  let out ← alloc.vec.from_elem core.clone.CloneU32 0#u32 i
  let i1 := Slice.len xi
  party.with_product_loop { start := 0#usize, «end» := i1 } xi product f out

/-- [nunatak_stateless::party::{nunatak_stateless::party::Run}::nonce_side]: loop body 0:
    Source: 'nunatak-stateless/src/party.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.party.Run.nonce_side_loop.body
  (i : Std.Usize) (v : alloc.vec.Vec party.NonceHeld)
  (v1 : alloc.vec.Vec party.Attempt) (keys1 : keys.Keys) (i1 : Std.Usize)
  (shown : Std.Usize) (k : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (own : alloc.vec.Vec Std.U32) («show» : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32) × (alloc.vec.Vec Std.U32)) ((alloc.vec.Vec Std.U32) ×
    (alloc.vec.Vec Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (own, «show»))
  | some j =>
    if j != i
    then
      let a ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          party.Attempt) v1 i1
      let v2 ← Array.index_usize keys1.pieces j
      let s := alloc.vec.Vec.deref v2
      let (cs1, cs2) ← sign.times_c a.c s
      let nh ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          party.NonceHeld) v k
      let v3 ← Array.index_usize nh.xi j
      let s1 := alloc.vec.Vec.deref v3
      let s2 := alloc.vec.Vec.deref cs1
      let psi ← party.with_product s1 s2 8#u32
      let _ ←
        alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
          U32.Insts.ZeroizeDefaultIsZeroes) cs1
      let _ ←
        alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
          U32.Insts.ZeroizeDefaultIsZeroes) cs2
      let s3 := alloc.vec.Vec.deref own
      let s4 := alloc.vec.Vec.deref psi
      let sum ← party.plus s3 s4
      let _ ←
        alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
          U32.Insts.ZeroizeDefaultIsZeroes) own
      if j = shown
      then ok (cont (iter1, sum, psi))
      else
        let _ ←
          alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
            U32.Insts.ZeroizeDefaultIsZeroes) psi
        ok (cont (iter1, sum, «show»))
    else ok (cont (iter1, own, «show»))

/-- [nunatak_stateless::party::{nunatak_stateless::party::Run}::nonce_side]: loop 0:
    Source: 'nunatak-stateless/src/party.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.party.Run.nonce_side_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (v : alloc.vec.Vec party.NonceHeld) (v1 : alloc.vec.Vec party.Attempt)
  (keys1 : keys.Keys) (i1 : Std.Usize) (shown : Std.Usize) (k : Std.Usize)
  (own : alloc.vec.Vec Std.U32) («show» : alloc.vec.Vec Std.U32) :
  Result ((alloc.vec.Vec Std.U32) × (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, own1, show1) => party.Run.nonce_side_loop.body i v v1 keys1 i1
      shown k iter1 own1 show1)
    (iter, own, «show»)

/-- [nunatak_stateless::party::{nunatak_stateless::party::Run}::nonce_side]:
    Source: 'nunatak-stateless/src/party.rs' -/
def _root_.nunatak_stateless.party.Run.nonce_side
  (self : party.Run) (keys1 : keys.Keys) (i : Std.Usize) :
  Result ((alloc.vec.Vec Std.U32) × (alloc.vec.Vec Std.U32))
  := do
  let (shown, _) ← party.Run.other self
  let a ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice party.Attempt)
      self.attempts i
  let own ← alloc.vec.from_elem core.clone.CloneU32 0#u32 params.NONCE_LEN
  party.Run.nonce_side_loop { start := 0#usize, «end» := params.PARTIES }
    self.me self.nonces self.attempts keys1 i shown a.nonce own
    (alloc.vec.Vec.new Std.U32)

/-- [nunatak_stateless::party::{nunatak_stateless::party::Run}::assemble]:
    Source: 'nunatak-stateless/src/party.rs' -/
def _root_.nunatak_stateless.party.Run.assemble
  (self : party.Run) (keys1 : keys.Keys) (i : Std.Usize)
  (shown : Slice Std.U32) (u : Slice Std.U32) (m : Slice Std.U32) :
  Result (core.result.Result (alloc.vec.Vec Std.U8) Abort)
  := do
  let (own, «show») ← party.Run.nonce_side self keys1 i
  let s := alloc.vec.Vec.deref own
  let psi ← party.plus shown s
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes) own
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes) «show»
  let s1 := alloc.vec.Vec.deref psi
  let o ← sign.high_test s1
  let b := core.option.Option.is_some o
  if b
  then
    let _ ←
      alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes) psi
    ok (core.result.Result.Err Abort.Claim)
  else
    let b1 ← party.masks_fit m
    if b1
    then
      let (dithers, masks) ← party.Run.four_pieces self keys1 i u m
      let t ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          party.Attempt) self.attempts i
      let s2 := alloc.vec.Vec.deref psi
      let nh ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          party.NonceHeld) self.nonces t.nonce
      let s3 := alloc.vec.Vec.deref nh.g
      let s4 := alloc.vec.Vec.deref dithers
      let s5 := alloc.vec.Vec.deref masks
      let response ← sign.response s2 s3 s4 s5
      let _ ←
        alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
          U32.Insts.ZeroizeDefaultIsZeroes) psi
      let _ ←
        alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
          U32.Insts.ZeroizeDefaultIsZeroes) dithers
      let _ ←
        alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
          I32.Insts.ZeroizeDefaultIsZeroes) masks
      let r ← core.option.Option.ok_or response Abort.Verify
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let s6 := alloc.vec.Vec.deref val
        ct.open_slice core.marker.CopyI32 s6
        let s7 := alloc.vec.Vec.deref t.c_tilde
        let s8 := alloc.vec.Vec.deref val
        let s9 := alloc.vec.Vec.deref t.w1
        let o1 ← sign.signature keys1.public s7 t.c s8 s9
        core.option.Option.ok_or o1 Abort.Verify
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
    else
      let _ ←
        alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
          U32.Insts.ZeroizeDefaultIsZeroes) psi
      ok (core.result.Result.Err Abort.Malformed)

/-- [nunatak_stateless::party::item_code]:
    Source: 'nunatak-stateless/src/party.rs' -/
def _root_.nunatak_stateless.party.item_code
  (nu : Std.U32) (a : Option Std.U32) : Result (alloc.vec.Vec Std.U8) := do
  match a with
  | none =>
    let out ← code.number (alloc.vec.Vec.new Std.U8) 1#u32
    code.number out nu
  | some a1 =>
    let out ← code.number (alloc.vec.Vec.new Std.U8) 0#u32
    let out1 ← code.number out nu
    code.number out1 a1

/-- [nunatak_stateless::party::{nunatak_stateless::party::Run}::check_tag]: loop body 0:
    Source: 'nunatak-stateless/src/party.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.party.Run.check_tag_loop.body
  (i : Std.Usize) (a : Array Std.U8 64#usize) (a1 : Array Std.U8 64#usize)
  (a2 : Array (Array Std.U8 32#usize) 4#usize) (polys : Slice Std.Usize)
  (prover : Std.Usize) (t : party.Attempt)
  (iter : core.ops.range.Range Std.Usize)
  (masks : alloc.vec.Vec (Array Std.U32 9#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U32 9#usize))) (party.Attempt × (alloc.vec.Vec (Array Std.U32
    9#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (t, masks))
  | some q =>
    let i1 ← Slice.index_usize polys q
    let code1 ←
      if i1 >= 5#usize
      then party.item_code t.nu (some t.a)
      else party.item_code t.nu none
    let a3 ← Array.index_usize a2 prover
    let s := alloc.vec.Vec.deref code1
    let i2 ← Slice.index_usize polys q
    let i3 ← lift (UScalar.cast .U32 i2)
    let i4 ← lift (UScalar.cast .U32 i)
    let a4 ← oracle.item_mask a3 a1 a s i3 i4
    let masks1 ← alloc.vec.Vec.push masks a4
    ok (cont (iter1, masks1))

/-- [nunatak_stateless::party::{nunatak_stateless::party::Run}::check_tag]: loop 0:
    Source: 'nunatak-stateless/src/party.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.party.Run.check_tag_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (a : Array Std.U8 64#usize) (a1 : Array Std.U8 64#usize)
  (a2 : Array (Array Std.U8 32#usize) 4#usize) (polys : Slice Std.Usize)
  (prover : Std.Usize) (t : party.Attempt)
  (masks : alloc.vec.Vec (Array Std.U32 9#usize)) :
  Result (party.Attempt × (alloc.vec.Vec (Array Std.U32 9#usize)))
  := do
  loop
    (fun (iter1, masks1) => party.Run.check_tag_loop.body i a a1 a2 polys
      prover t iter1 masks1)
    (iter, masks)

/-- [nunatak_stateless::party::{nunatak_stateless::party::Run}::check_tag]:
    Source: 'nunatak-stateless/src/party.rs' -/
def _root_.nunatak_stateless.party.Run.check_tag
  (self : party.Run) (keys1 : keys.Keys) (i : Std.Usize)
  (polys : Slice Std.Usize) (values : Slice Std.U32)
  (tag : Array Std.U32 9#usize) :
  Result (core.result.Result Unit Abort)
  := do
  let (_, other) ← party.Run.other self
  let prover ← Array.index_usize self.parties other
  let t ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice party.Attempt)
      self.attempts i
  let a ← Array.index_usize keys1.seeds prover
  let (chi, key_masks) ← tags.lasting a keys1.kd keys1.rules self.me
  let i1 := Slice.len polys
  let masks := alloc.vec.Vec.with_capacity (Array Std.U32 9#usize) i1
  let i2 := Slice.len polys
  let (t1, masks1) ←
    party.Run.check_tag_loop { start := 0#usize, «end» := i2 } self.me 
      self.mu keys1.kd keys1.seeds polys prover t masks
  let s := alloc.vec.Vec.deref masks1
  let s1 := alloc.vec.Vec.deref key_masks
  let want ← tags.expect chi s s1 t1.c polys values
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize
      9#usize (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes))
      masks1
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize
      9#usize (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes))
      key_masks
  let b ← nunatak.tags.same want tag
  if b
  then ok (core.result.Result.Ok ())
  else ok (core.result.Result.Err Abort.Tag)

/-- [nunatak_stateless::party::read_tag]:
    Source: 'nunatak-stateless/src/party.rs' -/
def _root_.nunatak_stateless.party.read_tag
  (bytes1 : Slice Std.U8) («at» : Std.Usize) :
  Result ((core.result.Result (Array Std.U32 9#usize) Abort) × Std.Usize)
  := do
  let i ← nunatak.tags.TAG_BYTES
  let (r, at1) ← link.read bytes1 «at» i
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let o ← nunatak.tags.decode val 0#usize
    let r1 ← core.option.Option.ok_or o Abort.Malformed
    ok (r1, at1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (Array Std.U32 9#usize) (core.convert.FromSame Abort) residual
    ok (r1, at1)

/-- [nunatak_stateless::party::read_values]: loop body 0:
    Source: 'nunatak-stateless/src/party.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.party.read_values_loop.body
  (val : alloc.vec.Vec Std.U32) (iter : core.ops.range.Range Std.Usize)
  (bad : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done bad)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) val i
    ok (cont (iter1, bad || (i1 >= mldsa.ring.Q)))

/-- [nunatak_stateless::party::read_values]: loop 0:
    Source: 'nunatak-stateless/src/party.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.party.read_values_loop
  (iter : core.ops.range.Range Std.Usize) (val : alloc.vec.Vec Std.U32)
  (bad : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, bad1) => party.read_values_loop.body val iter1 bad1)
    (iter, bad)

/-- [nunatak_stateless::party::read_values]:
    Source: 'nunatak-stateless/src/party.rs' -/
def _root_.nunatak_stateless.party.read_values
  (bytes1 : Slice Std.U8) («at» : Std.Usize) (count : Std.Usize) :
  Result ((core.result.Result wiped.Values Abort) × Std.Usize)
  := do
  let (r, at1) ← link.unpack bytes1 «at» count party.WIDE
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let bad ←
      party.read_values_loop { start := 0#usize, «end» := count } val false
    if bad
    then ok (core.result.Result.Err Abort.Malformed, at1)
    else ok (core.result.Result.Ok val, at1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        wiped.Values (core.convert.FromSame Abort) residual
    ok (r1, at1)

/-- [nunatak_stateless::party::{nunatak_stateless::party::Run}::take_release]:
    Source: 'nunatak-stateless/src/party.rs' -/
def _root_.nunatak_stateless.party.Run.take_release
  (self : party.Run) (keys1 : keys.Keys) (i : Std.Usize)
  (bytes1 : Slice Std.U8) («at» : Std.Usize) :
  Result ((core.result.Result Unit Abort) × party.Run × Std.Usize)
  := do
  let (r, at1) ← party.read_values bytes1 «at» params.NONCE_LEN
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (r1, at2) ← party.read_tag bytes1 at1
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let s ←
        lift (Array.to_slice
          (Array.make 5#usize [ 0#usize, 1#usize, 2#usize, 3#usize, 4#usize ]))
      let s1 := alloc.vec.Vec.deref val
      let r2 ← party.Run.check_tag self keys1 i s s1 val1
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let (r3, at3) ← link.unpack bytes1 at2 params.NONCE_LEN 3#u32
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue val2 =>
          let (r4, at4) ← link.unpack bytes1 at3 params.NONCE_LEN 8#u32
          let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r4
          match cf4 with
          | core.ops.control_flow.ControlFlow.Continue val3 =>
            let s2 := alloc.vec.Vec.deref val
            let s3 := alloc.vec.Vec.deref val2
            let s4 := alloc.vec.Vec.deref val3
            let r5 ← party.Run.assemble self keys1 i s2 s3 s4
            let cf5 ← core.result.Result.Insts.CoreOpsTry.branch r5
            match cf5 with
            | core.ops.control_flow.ControlFlow.Continue val4 =>
              ok (core.result.Result.Ok (),
                { self with signature := (some val4) }, at4)
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r6 ←
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  Unit (core.convert.FromSame Abort) residual
              ok (r6, self, at4)
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r5 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                Unit (core.convert.FromSame Abort) residual
            ok (r5, self, at4)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r4 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              Unit (core.convert.FromSame Abort) residual
          ok (r4, self, at3)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            Unit (core.convert.FromSame Abort) residual
        ok (r3, self, at2)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame Abort) residual
      ok (r2, self, at2)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame Abort) residual
    ok (r1, self, at1)

/-- [nunatak_stateless::party::t3_fails]: loop body 0:
    Source: 'nunatak-stateless/src/party.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.party.t3_fails_loop.body
  (values : Slice Std.U32) (iter : core.ops.range.Range Std.Usize)
  (bad : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32) Std.U32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done bad)
  | some i =>
    let i1 ← Slice.index_usize values i
    let i2 ← params.T3_LOW
    let i3 ← Slice.index_usize values i
    let i4 ← params.T3_END
    let i5 ← lift (UScalar.cast_fromBool .U32 ((i1 < i2) || (i3 >= i4)))
    let bad1 ← lift (bad ||| i5)
    ok (cont (iter1, bad1))

/-- [nunatak_stateless::party::t3_fails]: loop 0:
    Source: 'nunatak-stateless/src/party.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.party.t3_fails_loop
  (iter : core.ops.range.Range Std.Usize) (values : Slice Std.U32)
  (bad : Std.U32) :
  Result Std.U32
  := do
  loop
    (fun (iter1, bad1) => party.t3_fails_loop.body values iter1 bad1)
    (iter, bad)

/-- [nunatak_stateless::party::t3_fails]:
    Source: 'nunatak-stateless/src/party.rs' -/
def _root_.nunatak_stateless.party.t3_fails (values : Slice Std.U32) : Result Bool := do
  let i := Slice.len values
  let bad ← party.t3_fails_loop { start := 0#usize, «end» := i } values 0#u32
  ct.open core.core.marker.CopyBool (bad != 0#u32)

/-- [nunatak_stateless::party::poly]:
    Source: 'nunatak-stateless/src/party.rs' -/
def _root_.nunatak_stateless.party.poly
  (v : Slice Std.U32) (p : Std.Usize) : Result (alloc.vec.Vec Std.U32) := do
  let i ← 256#usize * p
  let i1 ← p + 1#usize
  let i2 ← 256#usize * i1
  let s ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      Std.U32) v { start := i, «end» := i2 }
  alloc.slice.Slice.to_vec core.clone.CloneU32 s

/-- [nunatak_stateless::party::{nunatak_stateless::party::Run}::check_refusal]:
    Source: 'nunatak-stateless/src/party.rs' -/
def _root_.nunatak_stateless.party.Run.check_refusal
  (self : party.Run) (keys1 : keys.Keys) (i : Std.Usize)
  (bytes1 : Slice Std.U8) («at» : Std.Usize) :
  Result ((core.result.Result Unit Abort) × party.Run × Std.Usize)
  := do
  let (r, at1) ← link.read_byte bytes1 «at»
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let p ← lift (UScalar.cast .Usize val)
    if p >= 5#usize
    then ok (core.result.Result.Err Abort.Malformed, self, at1)
    else
      let (r1, at2) ← party.read_values bytes1 at1 256#usize
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let (r2, at3) ← party.read_tag bytes1 at2
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue val2 =>
          let s ← lift (Array.to_slice (Array.make 1#usize [ p ]))
          let s1 := alloc.vec.Vec.deref val1
          let r3 ← party.Run.check_tag self keys1 i s s1 val2
          let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
          match cf3 with
          | core.ops.control_flow.ControlFlow.Continue _ =>
            let (own, «show») ← party.Run.nonce_side self keys1 i
            let s2 := alloc.vec.Vec.deref own
            let part ← party.poly s2 p
            let s3 := alloc.vec.Vec.deref val1
            let s4 := alloc.vec.Vec.deref part
            let v ← party.plus s3 s4
            let _ ←
              alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize
                (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes) own
            let _ ←
              alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize
                (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)
                «show»
            let _ ←
              alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize
                (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes) part
            let s5 := alloc.vec.Vec.deref v
            let b ← party.t3_fails s5
            if b
            then
              let a ←
                alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                  party.Attempt) self.attempts i
              let v1 ← alloc.vec.Vec.push self.report (link.Fact.High a.nu)
              ok (core.result.Result.Ok (), { self with report := v1 }, at3)
            else ok (core.result.Result.Err Abort.Claim, self, at3)
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r4 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                Unit (core.convert.FromSame Abort) residual
            ok (r4, self, at3)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r3 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              Unit (core.convert.FromSame Abort) residual
          ok (r3, self, at3)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            Unit (core.convert.FromSame Abort) residual
        ok (r2, self, at2)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame Abort) residual
    ok (r1, self, at1)

/-- [nunatak_stateless::party::{nunatak_stateless::party::Run}::passing]:
    Source: 'nunatak-stateless/src/party.rs' -/
def _root_.nunatak_stateless.party.Run.passing
  (self : party.Run) (k : Std.Usize) (a : Std.U32) :
  Result (core.result.Result Std.Usize Abort)
  := do
  let pass ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Option
      Std.Usize)) self.passes k
  match pass with
  | none => ok (core.result.Result.Err Abort.Claim)
  | some i =>
    let a1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice party.Attempt)
        self.attempts i
    if a1.a = a
    then ok (core.result.Result.Ok i)
    else ok (core.result.Result.Err Abort.Claim)

/-- [nunatak_stateless::party::{nunatak_stateless::party::Run}::recorded]: loop body 0:
    Source: 'nunatak-stateless/src/party.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.party.Run.recorded_loop.body
  (v : alloc.vec.Vec link.Fact) (fact : link.Fact)
  (iter : core.ops.range.Range Std.Usize) (found : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done found)
  | some i =>
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice link.Fact) v i
    let b ← link.Fact.Insts.CoreCmpPartialEqFact.eq f fact
    if b
    then ok (cont (iter1, true))
    else ok (cont (iter1, found))

/-- [nunatak_stateless::party::{nunatak_stateless::party::Run}::recorded]: loop 0:
    Source: 'nunatak-stateless/src/party.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.party.Run.recorded_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec link.Fact)
  (fact : link.Fact) (found : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, found1) => party.Run.recorded_loop.body v fact iter1 found1)
    (iter, found)

/-- [nunatak_stateless::party::{nunatak_stateless::party::Run}::recorded]:
    Source: 'nunatak-stateless/src/party.rs' -/
def _root_.nunatak_stateless.party.Run.recorded
  (self : party.Run) (fact : link.Fact) : Result Bool := do
  let i := alloc.vec.Vec.len self.report
  party.Run.recorded_loop { start := 0#usize, «end» := i } self.report fact
    false

/-- [nunatak_stateless::party::{nunatak_stateless::party::Run}::failed_all]: loop body 0:
    Source: 'nunatak-stateless/src/party.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.party.Run.failed_all_loop.body
  (v : alloc.vec.Vec party.Attempt) (k : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (last : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done last)
  | some i =>
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice party.Attempt)
        v i
    if a.nonce = k
    then
      let a1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          party.Attempt) v i
      let i1 ← a1.a + 1#u32
      if i1 = params.LIMIT
      then ok (cont (iter1, true))
      else ok (cont (iter1, last))
    else ok (cont (iter1, last))

/-- [nunatak_stateless::party::{nunatak_stateless::party::Run}::failed_all]: loop 0:
    Source: 'nunatak-stateless/src/party.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.party.Run.failed_all_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec party.Attempt)
  (k : Std.Usize) (last : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, last1) => party.Run.failed_all_loop.body v k iter1 last1)
    (iter, last)

/-- [nunatak_stateless::party::{nunatak_stateless::party::Run}::failed_all]:
    Source: 'nunatak-stateless/src/party.rs' -/
def _root_.nunatak_stateless.party.Run.failed_all (self : party.Run) (k : Std.Usize) : Result Bool := do
  let i := alloc.vec.Vec.len self.attempts
  let last ←
    party.Run.failed_all_loop { start := 0#usize, «end» := i } self.attempts k
      false
  if last
  then
    let o ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Option
        Std.Usize)) self.passes k
    let b := core.option.Option.is_none o
    if b
    then
      let nh ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          party.NonceHeld) self.nonces k
      party.Run.recorded self (link.Fact.High nh.nu)
    else ok false
  else ok false

/-- [nunatak_stateless::party::{nunatak_stateless::party::Run}::nine_nonce]:
    Source: 'nunatak-stateless/src/party.rs' -/
def _root_.nunatak_stateless.party.Run.nine_nonce
  (self : party.Run) (keys1 : keys.Keys) (k : Std.Usize)
  (bytes1 : Slice Std.U8) («at» : Std.Usize) (free : Bool) :
  Result ((core.result.Result Unit Abort) × party.Run × Std.Usize × Bool)
  := do
  let (r, at1) ← link.read_byte bytes1 «at»
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    if val = 0#u8
    then
      if free
      then
        let o ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Option
            Std.Usize)) self.passes k
        let b := core.option.Option.is_some o
        if b
        then
          let b1 := core.option.Option.is_none self.signature
          if b1
          then ok (core.result.Result.Err Abort.Claim, self, at1, true)
          else
            let b2 ← party.Run.failed_all self k
            if b2
            then ok (core.result.Result.Ok (), self, at1, true)
            else ok (core.result.Result.Ok (), self, at1, false)
        else
          let b1 ← party.Run.failed_all self k
          if b1
          then ok (core.result.Result.Ok (), self, at1, true)
          else ok (core.result.Result.Ok (), self, at1, false)
      else
        let b ← party.Run.failed_all self k
        if b
        then ok (core.result.Result.Ok (), self, at1, false)
        else ok (core.result.Result.Ok (), self, at1, false)
    else
      let (r1, at2) ← link.read_u32 bytes1 at1
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let r2 ← party.Run.passing self k val1
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue val2 =>
          if val = 1#u8
          then
            let (r3, self1, at3) ←
              party.Run.check_refusal self keys1 val2 bytes1 at2
            ok (r3, self1, at3, free)
          else
            if val != 2#u8
            then ok (core.result.Result.Err Abort.Claim, self, at2, free)
            else
              if free
              then
                let b := core.option.Option.is_some self.signature
                if b
                then ok (core.result.Result.Err Abort.Claim, self, at2, true)
                else
                  let (r3, self1, at3) ←
                    party.Run.take_release self keys1 val2 bytes1 at2
                  let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
                  match cf3 with
                  | core.ops.control_flow.ControlFlow.Continue _ =>
                    ok (core.result.Result.Ok (), self1, at3, false)
                  | core.ops.control_flow.ControlFlow.Break residual =>
                    let r4 ←
                      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                        Unit (core.convert.FromSame Abort) residual
                    ok (r4, self1, at3, true)
              else ok (core.result.Result.Err Abort.Claim, self, at2, false)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r3 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              Unit (core.convert.FromSame Abort) residual
          ok (r3, self, at2, free)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            Unit (core.convert.FromSame Abort) residual
        ok (r2, self, at2, free)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame Abort) residual
    ok (r1, self, at1, free)

/-- [nunatak_stateless::party::{nunatak_stateless::party::Run}::step_nine]: loop body 0:
    Source: 'nunatak-stateless/src/party.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.party.Run.step_nine_loop.body
  (keys1 : keys.Keys) (bytes1 : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize) (self : party.Run) («at» : Std.Usize)
  (free : Bool) (ok1 : Bool) (why : Abort) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × party.Run × Std.Usize
    × Bool × Bool × Abort) (party.Run × Std.Usize × Bool × Abort))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, «at», ok1, why))
  | some k =>
    if ok1
    then
      let (step, self1, at1, free1) ←
        party.Run.nine_nonce self keys1 k bytes1 «at» free
      match step with
      | core.result.Result.Ok _ =>
        ok (cont (iter1, self1, at1, free1, true, why))
      | core.result.Result.Err e =>
        ok (cont (iter1, self1, at1, free1, false, e))
    else ok (cont (iter1, self, «at», free, false, why))

/-- [nunatak_stateless::party::{nunatak_stateless::party::Run}::step_nine]: loop 0:
    Source: 'nunatak-stateless/src/party.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.party.Run.step_nine_loop
  (iter : core.ops.range.Range Std.Usize) (self : party.Run)
  (keys1 : keys.Keys) (bytes1 : Slice Std.U8) («at» : Std.Usize) (free : Bool)
  (ok1 : Bool) (why : Abort) :
  Result (party.Run × Std.Usize × Bool × Abort)
  := do
  loop
    (fun (iter1, self1, at1, free1, ok2, why1) => party.Run.step_nine_loop.body
      keys1 bytes1 iter1 self1 at1 free1 ok2 why1)
    (iter, self, «at», free, ok1, why)

/-- [nunatak_stateless::party::{nunatak_stateless::party::Run}::step_nine]:
    Source: 'nunatak-stateless/src/party.rs' -/
def _root_.nunatak_stateless.party.Run.step_nine
  (self : party.Run) (keys1 : keys.Keys) (bytes1 : Slice Std.U8) :
  Result ((core.result.Result Unit Abort) × party.Run)
  := do
  ct.open_slice core.marker.CopyU8 bytes1
  let i := alloc.vec.Vec.len self.nonces
  let (self1, «at», ok1, why) ←
    party.Run.step_nine_loop { start := 0#usize, «end» := i } self keys1 bytes1
      0#usize true true Abort.Malformed
  if ok1
  then
    let i1 := Slice.len bytes1
    if «at» != i1
    then ok (core.result.Result.Err Abort.Malformed, self1)
    else ok (core.result.Result.Ok (), self1)
  else ok (core.result.Result.Err why, self1)

/-- [nunatak_stateless::party::{nunatak_stateless::party::Run}::show_tag]: loop body 0:
    Source: 'nunatak-stateless/src/party.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.party.Run.show_tag_loop.body
  (v : alloc.vec.Vec (Array Std.U32 9#usize)) (i : Std.Usize)
  (polys : Slice Std.Usize) (items : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (t : party.Attempt)
  (base : alloc.vec.Vec (Array Std.U32 9#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × party.Attempt ×
    (alloc.vec.Vec (Array Std.U32 9#usize))) (party.Attempt × (alloc.vec.Vec
    (Array Std.U32 9#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (t, base))
  | some q =>
    let p ← Slice.index_usize polys q
    let (t1, «at») ←
      if p >= 5#usize
      then
        do
        let i1 ← 6#usize * i
        let i2 ← i1 + p
        let at1 ← i2 - 5#usize
        ok (t, at1)
      else
        do
        let i1 ← 6#usize * items
        let i2 ← 5#usize * t.nonce
        let i3 ← i1 + i2
        let at1 ← i3 + p
        ok (t, at1)
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U32
        9#usize)) v «at»
    let base1 ← alloc.vec.Vec.push base a
    ok (cont (iter1, t1, base1))

/-- [nunatak_stateless::party::{nunatak_stateless::party::Run}::show_tag]: loop 0:
    Source: 'nunatak-stateless/src/party.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.party.Run.show_tag_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array Std.U32 9#usize)) (i : Std.Usize)
  (polys : Slice Std.Usize) (t : party.Attempt) (items : Std.Usize)
  (base : alloc.vec.Vec (Array Std.U32 9#usize)) :
  Result (party.Attempt × (alloc.vec.Vec (Array Std.U32 9#usize)))
  := do
  loop
    (fun (iter1, t1, base1) => party.Run.show_tag_loop.body v i polys items
      iter1 t1 base1)
    (iter, t, base)

/-- [nunatak_stateless::party::{nunatak_stateless::party::Run}::show_tag]:
    Source: 'nunatak-stateless/src/party.rs' -/
def _root_.nunatak_stateless.party.Run.show_tag
  (self : party.Run) (keys1 : keys.Keys) (i : Std.Usize)
  (polys : Slice Std.Usize) :
  Result (Array Std.U32 9#usize)
  := do
  let (shown, _) ← party.Run.other self
  let t ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice party.Attempt)
      self.attempts i
  let items := alloc.vec.Vec.len self.session.items
  let i1 := Slice.len polys
  let base := alloc.vec.Vec.with_capacity (Array Std.U32 9#usize) i1
  let i2 := Slice.len polys
  let (t1, base1) ←
    party.Run.show_tag_loop { start := 0#usize, «end» := i2 } self.dealer_tags
      i polys t items base
  let s := alloc.vec.Vec.deref base1
  let i3 ← Array.index_usize self.parties 0#usize
  let a ← Array.index_usize keys1.key_tags shown
  let v ← Array.index_usize a i3
  let s1 := alloc.vec.Vec.deref v
  let tag ← tags.prove s s1 t1.c polys
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize
      9#usize (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) base1
  ok tag

/-- [nunatak_stateless::party::{nunatak_stateless::party::Run}::release]: loop body 0:
    Source: 'nunatak-stateless/src/party.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.party.Run.release_loop0.body
  (v : alloc.vec.Vec party.NonceHeld) (shown : Std.Usize) (k : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (u : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done u)
  | some c =>
    let nh ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        party.NonceHeld) v k
    let v1 ← Array.index_usize nh.dither shown
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) v1 c
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32) u
        c
    let i1 ← lift (UScalar.cast .U32 i)
    let u1 := index_mut_back i1
    ok (cont (iter1, u1))

/-- [nunatak_stateless::party::{nunatak_stateless::party::Run}::release]: loop 0:
    Source: 'nunatak-stateless/src/party.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.party.Run.release_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec party.NonceHeld)
  (shown : Std.Usize) (k : Std.Usize) (u : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, u1) => party.Run.release_loop0.body v shown k iter1 u1)
    (iter, u)

/-- [nunatak_stateless::party::{nunatak_stateless::party::Run}::release]: loop body 1:
    Source: 'nunatak-stateless/src/party.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.party.Run.release_loop1.body
  (masks : pieces.Masks) (iter : core.ops.range.Range Std.Usize)
  (m : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done m)
  | some c =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I32)
        masks.mask c
    let i1 ← i - params.MASK_LOW
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32) m
        c
    let i2 ← lift (IScalar.hcast .U32 i1)
    let m1 := index_mut_back i2
    ok (cont (iter1, m1))

/-- [nunatak_stateless::party::{nunatak_stateless::party::Run}::release]: loop 1:
    Source: 'nunatak-stateless/src/party.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.party.Run.release_loop1
  (iter : core.ops.range.Range Std.Usize) (masks : pieces.Masks)
  (m : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, m1) => party.Run.release_loop1.body masks iter1 m1)
    (iter, m)

/-- [nunatak_stateless::party::{nunatak_stateless::party::Run}::release]:
    Source: 'nunatak-stateless/src/party.rs' -/
def _root_.nunatak_stateless.party.Run.release
  (self : party.Run) (keys1 : keys.Keys) (i : Std.Usize)
  («show» : Slice Std.U32) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let (shown, _) ← party.Run.other self
  let a ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice party.Attempt)
      self.attempts i
  let a1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice party.Attempt)
      self.attempts i
  let a2 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice party.Attempt)
      self.attempts i
  let out1 ← alloc.vec.Vec.push out 2#u8
  let a3 ← lift (core.num.U32.to_le_bytes a1.a)
  let s ← lift (Array.to_slice a3)
  let out2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 s
  let out3 ← link.pack «show» party.WIDE out2
  let s1 ←
    lift (Array.to_slice
      (Array.make 5#usize [ 0#usize, 1#usize, 2#usize, 3#usize, 4#usize ]))
  let a4 ← party.Run.show_tag self keys1 i s1
  let out4 ← nunatak.tags.encode a4 out3
  let u ← alloc.vec.from_elem core.clone.CloneU32 0#u32 params.NONCE_LEN
  let u1 ←
    party.Run.release_loop0 { start := 0#usize, «end» := params.NONCE_LEN }
      self.nonces shown a2.nonce u
  let s2 := alloc.vec.Vec.deref u1
  let out5 ← link.pack s2 3#u32 out4
  let a5 ← Array.index_usize keys1.seeds shown
  let masks ← pieces.Masks.expand a5 keys1.kd self.mu a.nu a1.a
  let m ← alloc.vec.from_elem core.clone.CloneU32 0#u32 params.NONCE_LEN
  let m1 ←
    party.Run.release_loop1 { start := 0#usize, «end» := params.NONCE_LEN }
      masks m
  let s3 := alloc.vec.Vec.deref m1
  let out6 ← link.pack s3 8#u32 out5
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes) u1
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes) m1
  ok out6

/-- [nunatak_stateless::party::{nunatak_stateless::party::Run}::eight_decision]:
    Source: 'nunatak-stateless/src/party.rs' -/
def _root_.nunatak_stateless.party.Run.eight_decision
  (self : party.Run) (keys1 : keys.Keys) (i : Std.Usize)
  (bytes1 : Slice Std.U8) («at» : Std.Usize) (free : Bool)
  (out : alloc.vec.Vec Std.U8) :
  Result ((core.result.Result Bool Abort) × party.Run × Std.Usize ×
    (alloc.vec.Vec Std.U8))
  := do
  let (r, at1) ← party.read_values bytes1 «at» params.NONCE_LEN
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (r1, at2) ← party.read_tag bytes1 at1
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let s ←
        lift (Array.to_slice
          (Array.make 5#usize [ 0#usize, 1#usize, 2#usize, 3#usize, 4#usize ]))
      let s1 := alloc.vec.Vec.deref val
      let r2 ← party.Run.check_tag self keys1 i s s1 val1
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let (own, «show») ← party.Run.nonce_side self keys1 i
        let s2 := alloc.vec.Vec.deref val
        let s3 := alloc.vec.Vec.deref own
        let psi ← party.plus s2 s3
        let s4 := alloc.vec.Vec.deref psi
        let verdict ← sign.high_test s4
        let _ ←
          alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
            U32.Insts.ZeroizeDefaultIsZeroes) own
        let _ ←
          alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
            U32.Insts.ZeroizeDefaultIsZeroes) psi
        match verdict with
        | none =>
          let out1 ←
            if free
            then
              let s5 := alloc.vec.Vec.deref «show»
              party.Run.release self keys1 i s5 out
            else alloc.vec.Vec.push out 0#u8
          let _ ←
            alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
              U32.Insts.ZeroizeDefaultIsZeroes) «show»
          ok (core.result.Result.Ok false, self, at2, out1)
        | some p =>
          let a ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
              party.Attempt) self.attempts i
          let a1 ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
              party.Attempt) self.attempts i
          let out1 ← alloc.vec.Vec.push out 1#u8
          let a2 ← lift (core.num.U32.to_le_bytes a1.a)
          let s5 ← lift (Array.to_slice a2)
          let out2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 s5
          let i1 ← lift (UScalar.cast .U8 p)
          let out3 ← alloc.vec.Vec.push out2 i1
          let s6 := alloc.vec.Vec.deref «show»
          let part ← party.poly s6 p
          let s7 := alloc.vec.Vec.deref part
          let out4 ← link.pack s7 party.WIDE out3
          let _ ←
            alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
              U32.Insts.ZeroizeDefaultIsZeroes) part
          let _ ←
            alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
              U32.Insts.ZeroizeDefaultIsZeroes) «show»
          let s8 ← lift (Array.to_slice (Array.make 1#usize [ p ]))
          let a3 ← party.Run.show_tag self keys1 i s8
          let out5 ← nunatak.tags.encode a3 out4
          let v ← alloc.vec.Vec.push self.report (link.Fact.High a.nu)
          ok (core.result.Result.Ok true, { self with report := v }, at2, out5)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            Bool (core.convert.FromSame Abort) residual
        ok (r3, self, at2, out)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Bool (core.convert.FromSame Abort) residual
      ok (r2, self, at2, out)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Bool (core.convert.FromSame Abort) residual
    ok (r1, self, at1, out)

/-- [nunatak_stateless::party::{nunatak_stateless::party::Run}::fail_low]:
    Source: 'nunatak-stateless/src/party.rs' -/
def _root_.nunatak_stateless.party.Run.fail_low
  (self : party.Run) (i : Std.Usize) : Result party.Run := do
  let a ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice party.Attempt)
      self.attempts i
  let a1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice party.Attempt)
      self.attempts i
  let v ← alloc.vec.Vec.push self.report (link.Fact.Low a.nu a1.a)
  let i1 ← a1.a + 1#u32
  if i1 = params.LIMIT
  then
    let v1 ← alloc.vec.Vec.push v (link.Fact.High a.nu)
    ok { self with report := v1 }
  else ok { self with report := v }

/-- [nunatak_stateless::party::{nunatak_stateless::party::Run}::check_window]:
    Source: 'nunatak-stateless/src/party.rs' -/
def _root_.nunatak_stateless.party.Run.check_window
  (self : party.Run) (keys1 : keys.Keys) (i : Std.Usize)
  (bytes1 : Slice Std.U8) («at» : Std.Usize) :
  Result ((core.result.Result Unit Abort) × party.Run × Std.Usize)
  := do
  let (r, at1) ← link.read_byte bytes1 «at»
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let p ← lift (UScalar.cast .Usize val)
    if p >= 6#usize
    then ok (core.result.Result.Err Abort.Malformed, self, at1)
    else
      let (r1, at2) ← party.read_values bytes1 at1 256#usize
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let (r2, at3) ← party.read_tag bytes1 at2
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue val2 =>
          let i1 ← 5#usize + p
          let s ← lift (Array.to_slice (Array.make 1#usize [ i1 ]))
          let s1 := alloc.vec.Vec.deref val1
          let r3 ← party.Run.check_tag self keys1 i s s1 val2
          let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
          match cf3 with
          | core.ops.control_flow.ControlFlow.Continue _ =>
            let a ←
              alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                party.Attempt) self.attempts i
            let s2 := alloc.vec.Vec.deref a.own2
            let part ← party.poly s2 p
            let s3 := alloc.vec.Vec.deref val1
            let s4 := alloc.vec.Vec.deref part
            let v ← party.plus s3 s4
            let _ ←
              alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize
                (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes) part
            let s5 := alloc.vec.Vec.deref v
            let b ← sign.window_fails s5
            if b
            then
              let self1 ← party.Run.fail_low self i
              ok (core.result.Result.Ok (), self1, at3)
            else ok (core.result.Result.Err Abort.Claim, self, at3)
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r4 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                Unit (core.convert.FromSame Abort) residual
            ok (r4, self, at3)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r3 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              Unit (core.convert.FromSame Abort) residual
          ok (r3, self, at3)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            Unit (core.convert.FromSame Abort) residual
        ok (r2, self, at2)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame Abort) residual
    ok (r1, self, at1)

/-- [nunatak_stateless::party::{nunatak_stateless::party::Run}::eight_item]:
    Source: 'nunatak-stateless/src/party.rs' -/
def _root_.nunatak_stateless.party.Run.eight_item
  (self : party.Run) (keys1 : keys.Keys) (i : Std.Usize)
  (bytes1 : Slice Std.U8) («at» : Std.Usize) (pass : Option Std.Usize) :
  Result ((core.result.Result Unit Abort) × party.Run × Std.Usize × (Option
    Std.Usize))
  := do
  let (r, at1) ← link.read_byte bytes1 «at»
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    if val = 0#u8
    then
      let (r1, self1, at2) ← party.Run.check_window self keys1 i bytes1 at1
      ok (r1, self1, at2, pass)
    else
      if val != 1#u8
      then
        if val != 2#u8
        then ok (core.result.Result.Err Abort.Malformed, self, at1, pass)
        else
          let (r1, at2) ← party.read_values bytes1 at1 params.COMMIT_LEN
          let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
          match cf1 with
          | core.ops.control_flow.ControlFlow.Continue val1 =>
            let (r2, at3) ← party.read_tag bytes1 at2
            let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
            match cf2 with
            | core.ops.control_flow.ControlFlow.Continue val2 =>
              let s ←
                lift (Array.to_slice
                  (Array.make 6#usize [
                    5#usize, 6#usize, 7#usize, 8#usize, 9#usize, 10#usize
                    ]))
              let s1 := alloc.vec.Vec.deref val1
              let r3 ← party.Run.check_tag self keys1 i s s1 val2
              let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
              match cf3 with
              | core.ops.control_flow.ControlFlow.Continue _ =>
                let s2 := alloc.vec.Vec.deref val1
                let a ←
                  alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                    party.Attempt) self.attempts i
                let s3 := alloc.vec.Vec.deref a.own2
                let v ← party.plus s2 s3
                let s4 := alloc.vec.Vec.deref v
                let a1 ←
                  alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                    party.Attempt) self.attempts i
                let s5 := alloc.vec.Vec.deref a1.w1
                let a2 ←
                  alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                    party.Attempt) self.attempts i
                let s6 := alloc.vec.Vec.deref a2.ct0
                let verdict ← sign.low_test s4 s5 s6
                match verdict with
                | sign.Low.Pass =>
                  if val = 1#u8
                  then ok (core.result.Result.Err Abort.Claim, self, at3, pass)
                  else ok (core.result.Result.Ok (), self, at3, some i)
                | sign.Low.Window _ =>
                  if val = 2#u8
                  then ok (core.result.Result.Err Abort.Claim, self, at3, pass)
                  else
                    let self1 ← party.Run.fail_low self i
                    ok (core.result.Result.Ok (), self1, at3, pass)
                | sign.Low.Hints =>
                  if val = 2#u8
                  then ok (core.result.Result.Err Abort.Claim, self, at3, pass)
                  else
                    let self1 ← party.Run.fail_low self i
                    ok (core.result.Result.Ok (), self1, at3, pass)
              | core.ops.control_flow.ControlFlow.Break residual =>
                let r4 ←
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                    Unit (core.convert.FromSame Abort) residual
                ok (r4, self, at3, pass)
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r3 ←
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  Unit (core.convert.FromSame Abort) residual
              ok (r3, self, at3, pass)
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r2 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                Unit (core.convert.FromSame Abort) residual
            ok (r2, self, at2, pass)
      else
        let (r1, at2) ← party.read_values bytes1 at1 params.COMMIT_LEN
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue val1 =>
          let (r2, at3) ← party.read_tag bytes1 at2
          let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
          match cf2 with
          | core.ops.control_flow.ControlFlow.Continue val2 =>
            let s ←
              lift (Array.to_slice
                (Array.make 6#usize [
                  5#usize, 6#usize, 7#usize, 8#usize, 9#usize, 10#usize
                  ]))
            let s1 := alloc.vec.Vec.deref val1
            let r3 ← party.Run.check_tag self keys1 i s s1 val2
            let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
            match cf3 with
            | core.ops.control_flow.ControlFlow.Continue _ =>
              let s2 := alloc.vec.Vec.deref val1
              let a ←
                alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                  party.Attempt) self.attempts i
              let s3 := alloc.vec.Vec.deref a.own2
              let v ← party.plus s2 s3
              let s4 := alloc.vec.Vec.deref v
              let a1 ←
                alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                  party.Attempt) self.attempts i
              let s5 := alloc.vec.Vec.deref a1.w1
              let a2 ←
                alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                  party.Attempt) self.attempts i
              let s6 := alloc.vec.Vec.deref a2.ct0
              let verdict ← sign.low_test s4 s5 s6
              match verdict with
              | sign.Low.Pass =>
                if val = 1#u8
                then ok (core.result.Result.Err Abort.Claim, self, at3, pass)
                else ok (core.result.Result.Ok (), self, at3, some i)
              | sign.Low.Window _ =>
                if val = 2#u8
                then ok (core.result.Result.Err Abort.Claim, self, at3, pass)
                else
                  let self1 ← party.Run.fail_low self i
                  ok (core.result.Result.Ok (), self1, at3, pass)
              | sign.Low.Hints =>
                if val = 2#u8
                then ok (core.result.Result.Err Abort.Claim, self, at3, pass)
                else
                  let self1 ← party.Run.fail_low self i
                  ok (core.result.Result.Ok (), self1, at3, pass)
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r4 ←
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  Unit (core.convert.FromSame Abort) residual
              ok (r4, self, at3, pass)
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r3 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                Unit (core.convert.FromSame Abort) residual
            ok (r3, self, at3, pass)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r2 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              Unit (core.convert.FromSame Abort) residual
          ok (r2, self, at2, pass)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame Abort) residual
    ok (r1, self, at1, pass)

/-- [nunatak_stateless::party::{nunatak_stateless::party::Run}::eight_nonce]: loop body 0:
    Source: 'nunatak-stateless/src/party.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.party.Run.eight_nonce_loop.body
  (keys1 : keys.Keys) (k : Std.Usize) (bytes1 : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize) (self : party.Run) («at» : Std.Usize)
  (pass : Option Std.Usize) (ok1 : Bool) (why : Abort) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × party.Run × Std.Usize
    × (Option Std.Usize) × Bool × Abort) (party.Run × Std.Usize × (Option
    Std.Usize) × Bool × Abort))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, «at», pass, ok1, why))
  | some i =>
    if ok1
    then
      let b := core.option.Option.is_none pass
      if b
      then
        let a ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            party.Attempt) self.attempts i
        if a.nonce = k
        then
          let (step, self1, at1, pass1) ←
            party.Run.eight_item self keys1 i bytes1 «at» pass
          match step with
          | core.result.Result.Ok _ =>
            ok (cont (iter1, self1, at1, pass1, true, why))
          | core.result.Result.Err e =>
            ok (cont (iter1, self1, at1, pass1, false, e))
        else ok (cont (iter1, self, «at», pass, true, why))
      else ok (cont (iter1, self, «at», pass, true, why))
    else ok (cont (iter1, self, «at», pass, false, why))

/-- [nunatak_stateless::party::{nunatak_stateless::party::Run}::eight_nonce]: loop 0:
    Source: 'nunatak-stateless/src/party.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.party.Run.eight_nonce_loop
  (iter : core.ops.range.Range Std.Usize) (self : party.Run)
  (keys1 : keys.Keys) (k : Std.Usize) (bytes1 : Slice Std.U8)
  («at» : Std.Usize) (pass : Option Std.Usize) (ok1 : Bool) (why : Abort) :
  Result (party.Run × Std.Usize × (Option Std.Usize) × Bool × Abort)
  := do
  loop
    (fun (iter1, self1, at1, pass1, ok2, why1) =>
      party.Run.eight_nonce_loop.body keys1 k bytes1 iter1 self1 at1 pass1 ok2
      why1)
    (iter, self, «at», pass, ok1, why)

/-- [nunatak_stateless::party::{nunatak_stateless::party::Run}::eight_nonce]:
    Source: 'nunatak-stateless/src/party.rs' -/
def _root_.nunatak_stateless.party.Run.eight_nonce
  (self : party.Run) (keys1 : keys.Keys) (k : Std.Usize)
  (bytes1 : Slice Std.U8) («at» : Std.Usize) (free : Bool)
  (out : alloc.vec.Vec Std.U8) :
  Result ((core.result.Result Unit Abort) × party.Run × Std.Usize × Bool ×
    (alloc.vec.Vec Std.U8))
  := do
  let i := alloc.vec.Vec.len self.attempts
  let (self1, at1, pass, ok1, why) ←
    party.Run.eight_nonce_loop { start := 0#usize, «end» := i } self keys1 k
      bytes1 «at» none true Abort.Malformed
  if ok1
  then
    match pass with
    | none =>
      let out1 ← alloc.vec.Vec.push out 0#u8
      let b ← party.Run.failed_all self1 k
      if b
      then ok (core.result.Result.Ok (), self1, at1, free, out1)
      else ok (core.result.Result.Ok (), self1, at1, false, out1)
    | some i1 =>
      let (r, self2, at2, out1) ←
        party.Run.eight_decision self1 keys1 i1 bytes1 at1 free out
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        if val
        then ok (core.result.Result.Ok (), self2, at2, free, out1)
        else ok (core.result.Result.Ok (), self2, at2, false, out1)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r1 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            Unit (core.convert.FromSame Abort) residual
        ok (r1, self2, at2, free, out1)
  else ok (core.result.Result.Err why, self1, at1, free, out)

/-- [nunatak_stateless::party::{nunatak_stateless::party::Run}::step_eight]: loop body 0:
    Source: 'nunatak-stateless/src/party.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.party.Run.step_eight_loop.body
  (keys1 : keys.Keys) (bytes1 : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize) (self : party.Run) («at» : Std.Usize)
  (out : alloc.vec.Vec Std.U8) (free : Bool) (ok1 : Bool) (why : Abort) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × party.Run × Std.Usize
    × (alloc.vec.Vec Std.U8) × Bool × Bool × Abort) (party.Run × Std.Usize ×
    (alloc.vec.Vec Std.U8) × Bool × Abort))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, «at», out, ok1, why))
  | some k =>
    if ok1
    then
      let (step, self1, at1, free1, out1) ←
        party.Run.eight_nonce self keys1 k bytes1 «at» free out
      match step with
      | core.result.Result.Ok _ =>
        ok (cont (iter1, self1, at1, out1, free1, true, why))
      | core.result.Result.Err e =>
        ok (cont (iter1, self1, at1, out1, free1, false, e))
    else ok (cont (iter1, self, «at», out, free, false, why))

/-- [nunatak_stateless::party::{nunatak_stateless::party::Run}::step_eight]: loop 0:
    Source: 'nunatak-stateless/src/party.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.party.Run.step_eight_loop
  (iter : core.ops.range.Range Std.Usize) (self : party.Run)
  (keys1 : keys.Keys) (bytes1 : Slice Std.U8) («at» : Std.Usize)
  (out : alloc.vec.Vec Std.U8) (free : Bool) (ok1 : Bool) (why : Abort) :
  Result (party.Run × Std.Usize × (alloc.vec.Vec Std.U8) × Bool × Abort)
  := do
  loop
    (fun (iter1, self1, at1, out1, free1, ok2, why1) =>
      party.Run.step_eight_loop.body keys1 bytes1 iter1 self1 at1 out1 free1
      ok2 why1)
    (iter, self, «at», out, free, ok1, why)

/-- [nunatak_stateless::party::{nunatak_stateless::party::Run}::step_eight]:
    Source: 'nunatak-stateless/src/party.rs' -/
def _root_.nunatak_stateless.party.Run.step_eight
  (self : party.Run) (keys1 : keys.Keys) (bytes1 : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) Abort) × party.Run)
  := do
  ct.open_slice core.marker.CopyU8 bytes1
  let i := alloc.vec.Vec.len self.nonces
  let i1 ← party.HIGH_ENTRY * i
  let out := alloc.vec.Vec.with_capacity Std.U8 i1
  let i2 := alloc.vec.Vec.len self.nonces
  let (self1, «at», out1, ok1, why) ←
    party.Run.step_eight_loop { start := 0#usize, «end» := i2 } self keys1
      bytes1 0#usize out true true Abort.Malformed
  if ok1
  then
    let i3 := Slice.len bytes1
    if «at» != i3
    then
      let _ ←
        alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes) out1
      ok (core.result.Result.Err Abort.Malformed, self1)
    else ok (core.result.Result.Ok out1, self1)
  else
    let _ ←
      alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes) out1
    ok (core.result.Result.Err why, self1)

/-- [nunatak_stateless::party::{nunatak_stateless::party::Run}::seven_item]:
    Source: 'nunatak-stateless/src/party.rs' -/
def _root_.nunatak_stateless.party.Run.seven_item
  (self : party.Run) (keys1 : keys.Keys) (i : Std.Usize) (psi2 : Slice Std.U32)
  (out : alloc.vec.Vec Std.U8) :
  Result (party.Run × (alloc.vec.Vec Std.U8))
  := do
  let a ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice party.Attempt)
      self.attempts i
  let o ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Option
      Std.Usize)) self.passes a.nonce
  let b := core.option.Option.is_some o
  if b
  then ok (self, out)
  else
    let a1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice party.Attempt)
        self.attempts i
    let s := alloc.vec.Vec.deref a1.w1
    let a2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice party.Attempt)
        self.attempts i
    let s1 := alloc.vec.Vec.deref a2.ct0
    let verdict ← sign.low_test psi2 s s1
    match verdict with
    | sign.Low.Pass =>
      let out1 ← alloc.vec.Vec.push out 2#u8
      let a3 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          party.Attempt) self.attempts i
      let s2 := alloc.vec.Vec.deref a3.show2
      let out2 ← link.pack s2 party.WIDE out1
      let s3 ←
        lift (Array.to_slice
          (Array.make 6#usize [
            5#usize, 6#usize, 7#usize, 8#usize, 9#usize, 10#usize
            ]))
      let a4 ← party.Run.show_tag self keys1 i s3
      let out3 ← nunatak.tags.encode a4 out2
      let (own, «show») ← party.Run.nonce_side self keys1 i
      let s4 := alloc.vec.Vec.deref «show»
      let out4 ← link.pack s4 party.WIDE out3
      let _ ←
        alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
          U32.Insts.ZeroizeDefaultIsZeroes) own
      let _ ←
        alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
          U32.Insts.ZeroizeDefaultIsZeroes) «show»
      let s5 ←
        lift (Array.to_slice
          (Array.make 5#usize [ 0#usize, 1#usize, 2#usize, 3#usize, 4#usize ]))
      let a5 ← party.Run.show_tag self keys1 i s5
      let out5 ← nunatak.tags.encode a5 out4
      let (_, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Option
          Std.Usize)) self.passes a.nonce
      let v := index_mut_back (some i)
      ok ({ self with passes := v }, out5)
    | sign.Low.Window p =>
      let out1 ← alloc.vec.Vec.push out 0#u8
      let i1 ← lift (UScalar.cast .U8 p)
      let out2 ← alloc.vec.Vec.push out1 i1
      let a3 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          party.Attempt) self.attempts i
      let s2 := alloc.vec.Vec.deref a3.show2
      let part ← party.poly s2 p
      let s3 := alloc.vec.Vec.deref part
      let out3 ← link.pack s3 party.WIDE out2
      let _ ←
        alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
          U32.Insts.ZeroizeDefaultIsZeroes) part
      let i2 ← 5#usize + p
      let s4 ← lift (Array.to_slice (Array.make 1#usize [ i2 ]))
      let a4 ← party.Run.show_tag self keys1 i s4
      let out4 ← nunatak.tags.encode a4 out3
      let self1 ← party.Run.fail_low self i
      ok (self1, out4)
    | sign.Low.Hints =>
      let out1 ← alloc.vec.Vec.push out 1#u8
      let a3 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          party.Attempt) self.attempts i
      let s2 := alloc.vec.Vec.deref a3.show2
      let out2 ← link.pack s2 party.WIDE out1
      let s3 ←
        lift (Array.to_slice
          (Array.make 6#usize [
            5#usize, 6#usize, 7#usize, 8#usize, 9#usize, 10#usize
            ]))
      let a4 ← party.Run.show_tag self keys1 i s3
      let out3 ← nunatak.tags.encode a4 out2
      let self1 ← party.Run.fail_low self i
      ok (self1, out3)

/-- [nunatak_stateless::party::{nunatak_stateless::party::Run}::check_six]:
    Source: 'nunatak-stateless/src/party.rs' -/
def _root_.nunatak_stateless.party.Run.check_six
  (self : party.Run) (keys1 : keys.Keys) (i : Std.Usize)
  (bytes1 : Slice Std.U8) («at» : Std.Usize)
  (psi2 : alloc.vec.Vec (alloc.vec.Vec Std.U32)) :
  Result ((core.result.Result Unit Abort) × Std.Usize × (alloc.vec.Vec
    (alloc.vec.Vec Std.U32)))
  := do
  let (r, at1) ← party.read_values bytes1 «at» params.COMMIT_LEN
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (r1, at2) ← party.read_tag bytes1 at1
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let s ←
        lift (Array.to_slice
          (Array.make 6#usize [
            5#usize, 6#usize, 7#usize, 8#usize, 9#usize, 10#usize
            ]))
      let s1 := alloc.vec.Vec.deref val
      let r2 ← party.Run.check_tag self keys1 i s s1 val1
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let s2 := alloc.vec.Vec.deref val
        let a ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            party.Attempt) self.attempts i
        let s3 := alloc.vec.Vec.deref a.own2
        let v ← party.plus s2 s3
        let psi21 ← alloc.vec.Vec.push psi2 v
        ok (core.result.Result.Ok (), at2, psi21)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            Unit (core.convert.FromSame Abort) residual
        ok (r3, at2, psi2)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame Abort) residual
      ok (r2, at2, psi2)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame Abort) residual
    ok (r1, at1, psi2)

/-- [nunatak_stateless::party::{nunatak_stateless::party::Run}::step_seven]: loop body 0:
    Source: 'nunatak-stateless/src/party.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.party.Run.step_seven_loop0.body
  (s : link.Session) (r : adder.Role) (i : Std.Usize)
  (a : Array Std.Usize 3#usize) (a1 : Array Std.U8 64#usize)
  (a2 : Array Std.U8 64#usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (i3 : Std.Usize) (a3 : adder.Adder)
  (a4 : Array (Option (alloc.vec.Vec Std.U8)) 3#usize) (b : Bool)
  (v : alloc.vec.Vec party.NonceHeld)
  (v1 : alloc.vec.Vec (Array (alloc.vec.Vec Std.U32) 4#usize))
  (a5 : Array Std.U8 64#usize) (a6 : Array Std.U8 32#usize)
  (a7 : Array Std.U8 32#usize)
  (p : (nunatak.field.Gf256 × nunatak.field.Gf256)) (b1 : wiped.Bytes)
  (a8 : Array Std.U8 64#usize)
  (p1 : (nunatak.field.Gf256 × nunatak.field.Gf256)) (b2 : wiped.Bytes)
  (a9 : Array Std.U8 32#usize) (v2 : alloc.vec.Vec (Array Std.U32 9#usize))
  (v3 : alloc.vec.Vec party.Attempt) (v4 : alloc.vec.Vec (Option Std.Usize))
  (v5 : alloc.vec.Vec link.Fact) (i4 : Std.Usize)
  (o : Option (alloc.vec.Vec Std.U8)) (keys1 : keys.Keys)
  (bytes1 : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  («at» : Std.Usize) (psi2 : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (ok1 : Bool) (why : Abort) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize ×
    (alloc.vec.Vec (alloc.vec.Vec Std.U32)) × Bool × Abort) (Std.Usize ×
    (alloc.vec.Vec (alloc.vec.Vec Std.U32)) × Bool × Abort))
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none => ok (done («at», psi2, ok1, why))
  | some i5 =>
    if ok1
    then
      let (step, at1, psi21) ←
        party.Run.check_six
          {
            session := s,
            role := r,
            me := i,
            parties := a,
            mu := a1,
            view := a2,
            round := i1,
            exchanges := i2,
            words := i3,
            adder := a3,
            sent := a4,
            done := b,
            nonces := v,
            xi2 := v1,
            top_view := a5,
            salt := a6,
            dealer_salt := a7,
            other_pair := p,
            other_coins := b1,
            other_view := a8,
            dealer_pair := p1,
            dealer_coins := b2,
            eta_mac := a9,
            dealer_tags := v2,
            attempts := v3,
            passes := v4,
            report := v5,
            reported_until := i4,
            signature := o
          } keys1 i5 bytes1 «at» psi2
      match step with
      | core.result.Result.Ok _ => ok (cont (iter1, at1, psi21, true, why))
      | core.result.Result.Err e => ok (cont (iter1, at1, psi21, false, e))
    else ok (cont (iter1, «at», psi2, false, why))

/-- [nunatak_stateless::party::{nunatak_stateless::party::Run}::step_seven]: loop 0:
    Source: 'nunatak-stateless/src/party.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.party.Run.step_seven_loop0
  (iter : core.ops.range.Range Std.Usize) (s : link.Session) (r : adder.Role)
  (i : Std.Usize) (a : Array Std.Usize 3#usize) (a1 : Array Std.U8 64#usize)
  (a2 : Array Std.U8 64#usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (i3 : Std.Usize) (a3 : adder.Adder)
  (a4 : Array (Option (alloc.vec.Vec Std.U8)) 3#usize) (b : Bool)
  (v : alloc.vec.Vec party.NonceHeld)
  (v1 : alloc.vec.Vec (Array (alloc.vec.Vec Std.U32) 4#usize))
  (a5 : Array Std.U8 64#usize) (a6 : Array Std.U8 32#usize)
  (a7 : Array Std.U8 32#usize)
  (p : (nunatak.field.Gf256 × nunatak.field.Gf256)) (b1 : wiped.Bytes)
  (a8 : Array Std.U8 64#usize)
  (p1 : (nunatak.field.Gf256 × nunatak.field.Gf256)) (b2 : wiped.Bytes)
  (a9 : Array Std.U8 32#usize) (v2 : alloc.vec.Vec (Array Std.U32 9#usize))
  (v3 : alloc.vec.Vec party.Attempt) (v4 : alloc.vec.Vec (Option Std.Usize))
  (v5 : alloc.vec.Vec link.Fact) (i4 : Std.Usize)
  (o : Option (alloc.vec.Vec Std.U8)) (keys1 : keys.Keys)
  (bytes1 : Slice Std.U8) («at» : Std.Usize)
  (psi2 : alloc.vec.Vec (alloc.vec.Vec Std.U32)) (ok1 : Bool) (why : Abort) :
  Result (Std.Usize × (alloc.vec.Vec (alloc.vec.Vec Std.U32)) × Bool × Abort)
  := do
  loop
    (fun (iter1, at1, psi21, ok2, why1) => party.Run.step_seven_loop0.body s r
      i a a1 a2 i1 i2 i3 a3 a4 b v v1 a5 a6 a7 p b1 a8 p1 b2 a9 v2 v3 v4 v5 i4
      o keys1 bytes1 iter1 at1 psi21 ok2 why1)
    (iter, «at», psi2, ok1, why)

/-- [nunatak_stateless::party::{nunatak_stateless::party::Run}::step_seven]: loop body 1:
    Source: 'nunatak-stateless/src/party.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.party.Run.step_seven_loop1.body
  (keys1 : keys.Keys) (psi2 : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (iter : core.ops.range.Range Std.Usize) (self : party.Run)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × party.Run ×
    (alloc.vec.Vec Std.U8)) (party.Run × (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, out))
  | some i =>
    let v ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U32)) psi2 i
    let s := alloc.vec.Vec.deref v
    let (self1, out1) ← party.Run.seven_item self keys1 i s out
    ok (cont (iter1, self1, out1))

/-- [nunatak_stateless::party::{nunatak_stateless::party::Run}::step_seven]: loop 1:
    Source: 'nunatak-stateless/src/party.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.party.Run.step_seven_loop1
  (iter : core.ops.range.Range Std.Usize) (self : party.Run)
  (keys1 : keys.Keys) (psi2 : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (out : alloc.vec.Vec Std.U8) :
  Result (party.Run × (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, self1, out1) => party.Run.step_seven_loop1.body keys1 psi2
      iter1 self1 out1)
    (iter, self, out)

/-- [nunatak_stateless::party::{nunatak_stateless::party::Run}::step_seven]:
    Source: 'nunatak-stateless/src/party.rs' -/
def _root_.nunatak_stateless.party.Run.step_seven
  (self : party.Run) (keys1 : keys.Keys) (bytes1 : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) Abort) × party.Run)
  := do
  ct.open_slice core.marker.CopyU8 bytes1
  let i := alloc.vec.Vec.len self.attempts
  let psi2 := alloc.vec.Vec.with_capacity (alloc.vec.Vec Std.U32) i
  let i1 := alloc.vec.Vec.len self.attempts
  let («at», psi21, ok1, why) ←
    party.Run.step_seven_loop0 { start := 0#usize, «end» := i1 } self.session
      self.role self.me self.parties self.mu self.view self.round
      self.exchanges self.words self.adder self.sent self.done self.nonces
      self.xi2 self.top_view self.salt self.dealer_salt self.other_pair
      self.other_coins self.other_view self.dealer_pair self.dealer_coins
      self.eta_mac self.dealer_tags self.attempts self.passes self.report
      self.reported_until self.signature keys1 bytes1 0#usize psi2 true
      Abort.Malformed
  if ok1
  then
    let i2 := Slice.len bytes1
    if «at» != i2
    then
      let _ ←
        alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U32.Insts.ZeroizeDefaultIsZeroes)) psi21
      ok (core.result.Result.Err Abort.Malformed, self)
    else
      let i3 := alloc.vec.Vec.len self.attempts
      let i4 ← party.LOW_ENTRY
      let i5 ← i4 * i3
      let i6 := alloc.vec.Vec.len self.nonces
      let i7 ← party.HIGH_ENTRY * i6
      let i8 ← i5 + i7
      let out := alloc.vec.Vec.with_capacity Std.U8 i8
      let i9 := alloc.vec.Vec.len self.attempts
      let (self1, out1) ←
        party.Run.step_seven_loop1 { start := 0#usize, «end» := i9 } self keys1
          psi21 out
      let _ ←
        alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U32.Insts.ZeroizeDefaultIsZeroes)) psi21
      ok (core.result.Result.Ok out1, self1)
  else
    let _ ←
      alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) psi21
    ok (core.result.Result.Err why, self)

/-- [nunatak_stateless::party::{nunatak_stateless::party::Run}::step_six]: loop body 0:
    Source: 'nunatak-stateless/src/party.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.party.Run.step_six_loop.body
  (s : link.Session) (r : adder.Role) (i : Std.Usize)
  (a : Array Std.Usize 3#usize) (a1 : Array Std.U8 64#usize)
  (a2 : Array Std.U8 64#usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (i3 : Std.Usize) (a3 : adder.Adder)
  (a4 : Array (Option (alloc.vec.Vec Std.U8)) 3#usize) (b : Bool)
  (v : alloc.vec.Vec party.NonceHeld)
  (v1 : alloc.vec.Vec (Array (alloc.vec.Vec Std.U32) 4#usize))
  (a5 : Array Std.U8 64#usize) (a6 : Array Std.U8 32#usize)
  (a7 : Array Std.U8 32#usize)
  (p : (nunatak.field.Gf256 × nunatak.field.Gf256)) (b1 : wiped.Bytes)
  (a8 : Array Std.U8 64#usize)
  (p1 : (nunatak.field.Gf256 × nunatak.field.Gf256)) (b2 : wiped.Bytes)
  (a9 : Array Std.U8 32#usize) (v2 : alloc.vec.Vec (Array Std.U32 9#usize))
  (v3 : alloc.vec.Vec party.Attempt) (v4 : alloc.vec.Vec (Option Std.Usize))
  (v5 : alloc.vec.Vec link.Fact) (i4 : Std.Usize)
  (o : Option (alloc.vec.Vec Std.U8)) (keys1 : keys.Keys)
  (all : Array Std.Usize 6#usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none => ok (done out)
  | some i5 =>
    let a10 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice party.Attempt)
        v3 i5
    let s1 := alloc.vec.Vec.deref a10.show2
    let out1 ← link.pack s1 party.WIDE out
    let s2 ← lift (Array.to_slice all)
    let a11 ←
      party.Run.show_tag
        {
          session := s,
          role := r,
          me := i,
          parties := a,
          mu := a1,
          view := a2,
          round := i1,
          exchanges := i2,
          words := i3,
          adder := a3,
          sent := a4,
          done := b,
          nonces := v,
          xi2 := v1,
          top_view := a5,
          salt := a6,
          dealer_salt := a7,
          other_pair := p,
          other_coins := b1,
          other_view := a8,
          dealer_pair := p1,
          dealer_coins := b2,
          eta_mac := a9,
          dealer_tags := v2,
          attempts := v3,
          passes := v4,
          report := v5,
          reported_until := i4,
          signature := o
        } keys1 i5 s2
    let out2 ← nunatak.tags.encode a11 out1
    ok (cont (iter1, out2))

/-- [nunatak_stateless::party::{nunatak_stateless::party::Run}::step_six]: loop 0:
    Source: 'nunatak-stateless/src/party.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.party.Run.step_six_loop
  (iter : core.ops.range.Range Std.Usize) (s : link.Session) (r : adder.Role)
  (i : Std.Usize) (a : Array Std.Usize 3#usize) (a1 : Array Std.U8 64#usize)
  (a2 : Array Std.U8 64#usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (i3 : Std.Usize) (a3 : adder.Adder)
  (a4 : Array (Option (alloc.vec.Vec Std.U8)) 3#usize) (b : Bool)
  (v : alloc.vec.Vec party.NonceHeld)
  (v1 : alloc.vec.Vec (Array (alloc.vec.Vec Std.U32) 4#usize))
  (a5 : Array Std.U8 64#usize) (a6 : Array Std.U8 32#usize)
  (a7 : Array Std.U8 32#usize)
  (p : (nunatak.field.Gf256 × nunatak.field.Gf256)) (b1 : wiped.Bytes)
  (a8 : Array Std.U8 64#usize)
  (p1 : (nunatak.field.Gf256 × nunatak.field.Gf256)) (b2 : wiped.Bytes)
  (a9 : Array Std.U8 32#usize) (v2 : alloc.vec.Vec (Array Std.U32 9#usize))
  (v3 : alloc.vec.Vec party.Attempt) (v4 : alloc.vec.Vec (Option Std.Usize))
  (v5 : alloc.vec.Vec link.Fact) (i4 : Std.Usize)
  (o : Option (alloc.vec.Vec Std.U8)) (keys1 : keys.Keys)
  (out : alloc.vec.Vec Std.U8) (all : Array Std.Usize 6#usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => party.Run.step_six_loop.body s r i a a1 a2 i1 i2 i3
      a3 a4 b v v1 a5 a6 a7 p b1 a8 p1 b2 a9 v2 v3 v4 v5 i4 o keys1 all iter1
      out1)
    (iter, out)

/-- [nunatak_stateless::party::{nunatak_stateless::party::Run}::step_six]:
    Source: 'nunatak-stateless/src/party.rs' -/
def _root_.nunatak_stateless.party.Run.step_six
  (self : party.Run) (keys1 : keys.Keys) : Result (alloc.vec.Vec Std.U8) := do
  let i := alloc.vec.Vec.len self.attempts
  let i1 ← party.LOW_ENTRY
  let i2 ← i1 * i
  let out := alloc.vec.Vec.with_capacity Std.U8 i2
  let i3 := alloc.vec.Vec.len self.attempts
  party.Run.step_six_loop { start := 0#usize, «end» := i3 } self.session
    self.role self.me self.parties self.mu self.view self.round self.exchanges
    self.words self.adder self.sent self.done self.nonces self.xi2
    self.top_view self.salt self.dealer_salt self.other_pair self.other_coins
    self.other_view self.dealer_pair self.dealer_coins self.eta_mac
    self.dealer_tags self.attempts self.passes self.report self.reported_until
    self.signature keys1 out
    (Array.make 6#usize [
      5#usize, 6#usize, 7#usize, 8#usize, 9#usize, 10#usize
      ])

/-- [nunatak_stateless::party::link_commit_xi]:
    Source: 'nunatak-stateless/src/party.rs' -/
def _root_.nunatak_stateless.party.link_commit_xi
  (x : Slice Std.U64) : Result (alloc.vec.Vec Std.U32) := do
  pieces.commit_xi x

/-- [nunatak_stateless::party::{nunatak_stateless::party::Run}::nonce_place]: loop body 0:
    Source: 'nunatak-stateless/src/party.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.party.Run.nonce_place_loop.body
  (v : alloc.vec.Vec party.NonceHeld) (nu : Std.U32)
  (iter : core.ops.range.Range Std.Usize) (k : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done k)
  | some i =>
    let nh ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        party.NonceHeld) v i
    if nh.nu = nu
    then ok (cont (iter1, i))
    else ok (cont (iter1, k))

/-- [nunatak_stateless::party::{nunatak_stateless::party::Run}::nonce_place]: loop 0:
    Source: 'nunatak-stateless/src/party.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.party.Run.nonce_place_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec party.NonceHeld)
  (nu : Std.U32) (k : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, k1) => party.Run.nonce_place_loop.body v nu iter1 k1)
    (iter, k)

/-- [nunatak_stateless::party::{nunatak_stateless::party::Run}::nonce_place]:
    Source: 'nunatak-stateless/src/party.rs' -/
def _root_.nunatak_stateless.party.Run.nonce_place
  (self : party.Run) (nu : Std.U32) : Result Std.Usize := do
  let i := alloc.vec.Vec.len self.nonces
  party.Run.nonce_place_loop { start := 0#usize, «end» := i } self.nonces nu
    0#usize

/-- [nunatak_stateless::party::{nunatak_stateless::party::Run}::prepare_attempt]: loop body 0:
    Source: 'nunatak-stateless/src/party.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.party.Run.prepare_attempt_loop0.body
  (h : Slice Std.U32) (i : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (w1 : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done w1)
  | some c =>
    let i1 ← params.COMMIT_LEN * i
    let i2 ← i1 + c
    let i3 ← Slice.index_usize h i2
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U8) w1
        c
    let i4 ← lift (UScalar.cast .U8 i3)
    let w11 := index_mut_back i4
    ok (cont (iter1, w11))

/-- [nunatak_stateless::party::{nunatak_stateless::party::Run}::prepare_attempt]: loop 0:
    Source: 'nunatak-stateless/src/party.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.party.Run.prepare_attempt_loop0
  (iter : core.ops.range.Range Std.Usize) (h : Slice Std.U32) (i : Std.Usize)
  (w1 : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, w11) => party.Run.prepare_attempt_loop0.body h i iter1 w11)
    (iter, w1)

/-- [nunatak_stateless::party::{nunatak_stateless::party::Run}::prepare_attempt]: loop body 1:
    Source: 'nunatak-stateless/src/party.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.party.Run.prepare_attempt_loop1.body
  (i : Std.Usize) (v : alloc.vec.Vec (Array (alloc.vec.Vec Std.U32) 4#usize))
  (a : Array (alloc.vec.Vec Std.U32) 4#usize) (i1 : Std.Usize)
  (shown : Std.Usize) (c : Array Std.U32 256#usize)
  (iter : core.ops.range.Range Std.Usize) (own2 : alloc.vec.Vec Std.U32)
  (show2 : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32) × (alloc.vec.Vec Std.U32)) ((alloc.vec.Vec Std.U32) ×
    (alloc.vec.Vec Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (own2, show2))
  | some j =>
    if j != i
    then
      let v1 ← Array.index_usize a j
      let s := alloc.vec.Vec.deref v1
      let (cs1, cs2) ← sign.times_c c s
      let a1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
          (alloc.vec.Vec Std.U32) 4#usize)) v i1
      let v2 ← Array.index_usize a1 j
      let s1 := alloc.vec.Vec.deref v2
      let s2 := alloc.vec.Vec.deref cs2
      let i2 ← mldsa.ring.Q - 16#u32
      let psi2 ← party.with_product s1 s2 i2
      let _ ←
        alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
          U32.Insts.ZeroizeDefaultIsZeroes) cs1
      let _ ←
        alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
          U32.Insts.ZeroizeDefaultIsZeroes) cs2
      let s3 := alloc.vec.Vec.deref own2
      let s4 := alloc.vec.Vec.deref psi2
      let sum ← party.plus s3 s4
      let _ ←
        alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
          U32.Insts.ZeroizeDefaultIsZeroes) own2
      let show21 ←
        if j = shown
        then alloc.vec.CloneVec.clone core.clone.CloneU32 psi2
        else ok show2
      let _ ←
        alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
          U32.Insts.ZeroizeDefaultIsZeroes) psi2
      ok (cont (iter1, sum, show21))
    else ok (cont (iter1, own2, show2))

/-- [nunatak_stateless::party::{nunatak_stateless::party::Run}::prepare_attempt]: loop 1:
    Source: 'nunatak-stateless/src/party.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.party.Run.prepare_attempt_loop1
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (v : alloc.vec.Vec (Array (alloc.vec.Vec Std.U32) 4#usize))
  (a : Array (alloc.vec.Vec Std.U32) 4#usize) (i1 : Std.Usize)
  (shown : Std.Usize) (c : Array Std.U32 256#usize)
  (own2 : alloc.vec.Vec Std.U32) (show2 : alloc.vec.Vec Std.U32) :
  Result ((alloc.vec.Vec Std.U32) × (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, own21, show21) => party.Run.prepare_attempt_loop1.body i v a
      i1 shown c iter1 own21 show21)
    (iter, own2, show2)

/-- [nunatak_stateless::party::{nunatak_stateless::party::Run}::prepare_attempt]:
    Source: 'nunatak-stateless/src/party.rs' -/
def _root_.nunatak_stateless.party.Run.prepare_attempt
  (self : party.Run) (keys1 : keys.Keys) (h : Slice Std.U32) (i : Std.Usize) :
  Result party.Attempt
  := do
  let (shown, _) ← party.Run.other self
  let (nu, a) ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.U32 ×
      Std.U32)) self.session.items i
  let k ← party.Run.nonce_place self nu
  let w1 ← alloc.vec.from_elem core.clone.CloneU8 0#u8 params.COMMIT_LEN
  let w11 ←
    party.Run.prepare_attempt_loop0
      { start := 0#usize, «end» := params.COMMIT_LEN } h i w1
  let s := alloc.vec.Vec.deref w11
  let (c_tilde, c) ← sign.challenge self.mu s
  let s1 := alloc.vec.Vec.deref keys1.t0
  let ct0 ← sign.ct0 c s1
  let nh ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice party.NonceHeld)
      self.nonces k
  let s2 := alloc.vec.Vec.deref nh.g
  let v ← pieces.shift keys1.public.a s2
  let s3 := alloc.vec.Vec.deref v
  let own2 ← party.link_commit_xi s3
  let (own21, show2) ←
    party.Run.prepare_attempt_loop1
      { start := 0#usize, «end» := params.PARTIES } self.me self.xi2
      keys1.pieces i shown c own2 (alloc.vec.Vec.new Std.U32)
  ok { nu, a, nonce := k, w1 := w11, c_tilde, c, ct0, show2, own2 := own21 }

/-- [nunatak_stateless::party::{impl core::ops::drop::Drop for nunatak_stateless::party::Attempt}::drop]:
    Source: 'nunatak-stateless/src/party.rs' -/
def _root_.nunatak_stateless.party.Attempt.Insts.CoreOpsDropDrop.drop
  (self : party.Attempt) : Result party.Attempt := do
  let v ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes) self.show2
  let v1 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes) self.own2
  ok { self with show2 := v, own2 := v1 }

/-- [nunatak_stateless::party::{nunatak_stateless::party::Run}::prepare_attempts]: loop body 0:
    Source: 'nunatak-stateless/src/party.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.party.Run.prepare_attempts_loop.body
  (k : link.Kind) (i : Std.U8) (a : Array Std.Usize 3#usize)
  (v : alloc.vec.Vec Std.U8) (v1 : alloc.vec.Vec (Std.U32 × Std.U32))
  (r : adder.Role) (i1 : Std.Usize) (a1 : Array Std.Usize 3#usize)
  (a2 : Array Std.U8 64#usize) (a3 : Array Std.U8 64#usize) (i2 : Std.Usize)
  (i3 : Std.Usize) (i4 : Std.Usize) (a4 : adder.Adder)
  (a5 : Array (Option (alloc.vec.Vec Std.U8)) 3#usize) (b : Bool)
  (v2 : alloc.vec.Vec party.NonceHeld)
  (v3 : alloc.vec.Vec (Array (alloc.vec.Vec Std.U32) 4#usize))
  (a6 : Array Std.U8 64#usize) (a7 : Array Std.U8 32#usize)
  (a8 : Array Std.U8 32#usize)
  (p : (nunatak.field.Gf256 × nunatak.field.Gf256)) (b1 : wiped.Bytes)
  (a9 : Array Std.U8 64#usize)
  (p1 : (nunatak.field.Gf256 × nunatak.field.Gf256)) (b2 : wiped.Bytes)
  (a10 : Array Std.U8 32#usize) (v4 : alloc.vec.Vec (Array Std.U32 9#usize))
  (v5 : alloc.vec.Vec (Option Std.Usize)) (v6 : alloc.vec.Vec link.Fact)
  (i5 : Std.Usize) (o : Option (alloc.vec.Vec Std.U8)) (keys1 : keys.Keys)
  (h : Slice Std.U32) (iter : core.ops.range.Range Std.Usize)
  (v7 : alloc.vec.Vec party.Attempt) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    party.Attempt)) (alloc.vec.Vec party.Attempt))
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none => ok (done v7)
  | some i6 =>
    let attempt ←
      party.Run.prepare_attempt
        {
          session :=
            { kind := k, plan := i, roles := a, message := v, items := v1 },
          role := r,
          me := i1,
          parties := a1,
          mu := a2,
          view := a3,
          round := i2,
          exchanges := i3,
          words := i4,
          adder := a4,
          sent := a5,
          done := b,
          nonces := v2,
          xi2 := v3,
          top_view := a6,
          salt := a7,
          dealer_salt := a8,
          other_pair := p,
          other_coins := b1,
          other_view := a9,
          dealer_pair := p1,
          dealer_coins := b2,
          eta_mac := a10,
          dealer_tags := v4,
          attempts := v7,
          passes := v5,
          report := v6,
          reported_until := i5,
          signature := o
        } keys1 h i6
    let v8 ← alloc.vec.Vec.push v7 attempt
    ok (cont (iter1, v8))

/-- [nunatak_stateless::party::{nunatak_stateless::party::Run}::prepare_attempts]: loop 0:
    Source: 'nunatak-stateless/src/party.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.party.Run.prepare_attempts_loop
  (iter : core.ops.range.Range Std.Usize) (k : link.Kind) (i : Std.U8)
  (a : Array Std.Usize 3#usize) (v : alloc.vec.Vec Std.U8)
  (v1 : alloc.vec.Vec (Std.U32 × Std.U32)) (r : adder.Role) (i1 : Std.Usize)
  (a1 : Array Std.Usize 3#usize) (a2 : Array Std.U8 64#usize)
  (a3 : Array Std.U8 64#usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (i4 : Std.Usize) (a4 : adder.Adder)
  (a5 : Array (Option (alloc.vec.Vec Std.U8)) 3#usize) (b : Bool)
  (v2 : alloc.vec.Vec party.NonceHeld)
  (v3 : alloc.vec.Vec (Array (alloc.vec.Vec Std.U32) 4#usize))
  (a6 : Array Std.U8 64#usize) (a7 : Array Std.U8 32#usize)
  (a8 : Array Std.U8 32#usize)
  (p : (nunatak.field.Gf256 × nunatak.field.Gf256)) (b1 : wiped.Bytes)
  (a9 : Array Std.U8 64#usize)
  (p1 : (nunatak.field.Gf256 × nunatak.field.Gf256)) (b2 : wiped.Bytes)
  (a10 : Array Std.U8 32#usize) (v4 : alloc.vec.Vec (Array Std.U32 9#usize))
  (v5 : alloc.vec.Vec party.Attempt) (v6 : alloc.vec.Vec (Option Std.Usize))
  (v7 : alloc.vec.Vec link.Fact) (i5 : Std.Usize)
  (o : Option (alloc.vec.Vec Std.U8)) (keys1 : keys.Keys) (h : Slice Std.U32) :
  Result (alloc.vec.Vec party.Attempt)
  := do
  loop
    (fun (iter1, v8) => party.Run.prepare_attempts_loop.body k i a v v1 r i1 a1
      a2 a3 i2 i3 i4 a4 a5 b v2 v3 a6 a7 a8 p b1 a9 p1 b2 a10 v4 v6 v7 i5 o
      keys1 h iter1 v8)
    (iter, v5)

/-- [nunatak_stateless::party::{nunatak_stateless::party::Run}::prepare_attempts]:
    Source: 'nunatak-stateless/src/party.rs' -/
def _root_.nunatak_stateless.party.Run.prepare_attempts
  (self : party.Run) (keys1 : keys.Keys) (h : Slice Std.U32) :
  Result party.Run
  := do
  let i := alloc.vec.Vec.len self.session.items
  let v := alloc.vec.Vec.with_capacity party.Attempt i
  let i1 := alloc.vec.Vec.len self.session.items
  let v1 ←
    party.Run.prepare_attempts_loop { start := 0#usize, «end» := i1 }
      self.session.kind self.session.plan self.session.roles
      self.session.message self.session.items self.role self.me self.parties
      self.mu self.view self.round self.exchanges self.words self.adder
      self.sent self.done self.nonces self.xi2 self.top_view self.salt
      self.dealer_salt self.other_pair self.other_coins self.other_view
      self.dealer_pair self.dealer_coins self.eta_mac self.dealer_tags v
      self.passes self.report self.reported_until self.signature keys1 h
  let i2 := alloc.vec.Vec.len self.nonces
  let v2 ←
    alloc.vec.from_elem (core.option.Option.Insts.CoreCloneClone
      core.clone.CloneUsize) none i2
  ok { self with attempts := v1, passes := v2 }

/-- [nunatak_stateless::party::words_of]:
    Source: 'nunatak-stateless/src/party.rs' -/
def _root_.nunatak_stateless.party.words_of
  (bytes1 : Slice Std.U8) :
  Result (core.result.Result (alloc.vec.Vec Std.U64) Abort)
  := do
  let i := Slice.len bytes1
  let b ← core.num.Usize.is_multiple_of i 8#usize
  if b
  then
    let i1 := Slice.len bytes1
    let i2 ← i1 / 8#usize
    let (r, _) ← link.read_words bytes1 0#usize i2
    ok r
  else ok (core.result.Result.Err Abort.Malformed)

/-- [nunatak_stateless::party::{nunatak_stateless::party::Run}::unmask]:
    Source: 'nunatak-stateless/src/party.rs' -/
def _root_.nunatak_stateless.party.Run.unmask
  (self : party.Run) (keys1 : keys.Keys) (bytes1 : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U32) Abort) × party.Run)
  := do
  let (other_seed, _) ← party.Run.other self
  let p ← adder.Adder.impl.plan self.adder
  let top_words ← p.top * self.words
  let i ← 8#usize * top_words
  let (r, «at») ← link.read bytes1 0#usize i
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (r1, at1) ← link.read_key bytes1 «at»
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let i1 := Slice.len bytes1
      if at1 != i1
      then ok (core.result.Result.Err Abort.Malformed, self)
      else
        let a ← Array.index_usize keys1.seeds other_seed
        let a1 ← link.eta_mac a self.top_view val
        let s ← lift (Array.to_slice a1)
        let s1 ← lift (Array.to_slice val1)
        let b ← code.same s s1
        if b
        then
          let r2 ← party.words_of val
          let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
          match cf2 with
          | core.ops.control_flow.ControlFlow.Continue val2 =>
            let s2 := alloc.vec.Vec.deref val2
            let o ← adder.Adder.output self.adder s2
            let r3 ← core.option.Option.ok_or o Abort.Malformed
            let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
            match cf3 with
            | core.ops.control_flow.ControlFlow.Continue val3 =>
              let s3 := alloc.vec.Vec.deref val3
              ct.open_slice core.marker.CopyU32 s3
              ok (core.result.Result.Ok val3, self)
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r4 ←
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  (alloc.vec.Vec Std.U32) (core.convert.FromSame Abort)
                  residual
              ok (r4, self)
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r3 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                (alloc.vec.Vec Std.U32) (core.convert.FromSame Abort) residual
            ok (r3, self)
        else ok (core.result.Result.Err Abort.Tag, self)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U32) (core.convert.FromSame Abort) residual
      ok (r2, self)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U32) (core.convert.FromSame Abort) residual
    ok (r1, self)

/-- [nunatak_stateless::party::coins_used]:
    Source: 'nunatak-stateless/src/party.rs' -/
def _root_.nunatak_stateless.party.coins_used
  (kd : Array Std.U8 64#usize) (coins : Slice Std.U8) :
  Result (Array Std.U8 64#usize)
  := do
  let v := alloc.vec.Vec.with_capacity Std.U8 party.COINS_ROOM
  let s ← lift (Array.to_slice kd)
  let v1 ← code.fixed v s
  let v2 ← code.string v1 coins
  let s1 ←
    lift (Array.to_slice
      (Array.make 10#usize [
        99#u8, 111#u8, 105#u8, 110#u8, 115#u8, 45#u8, 117#u8, 115#u8, 101#u8,
        100#u8
        ]))
  let s2 := alloc.vec.Vec.deref v2
  oracle.view s1 s2

/-- [nunatak_stateless::party::{nunatak_stateless::party::Run}::dealer_proof_fails]:
    Source: 'nunatak-stateless/src/party.rs' -/
def _root_.nunatak_stateless.party.Run.dealer_proof_fails
  (self : party.Run) (keys1 : keys.Keys)
  (theirs : (nunatak.field.Gf256 × nunatak.field.Gf256))
  (hash : Array Std.U8 64#usize) :
  Result Std.U64
  := do
  let v := self.dealer_coins
  let s := alloc.vec.Vec.deref v
  let used ← party.coins_used keys1.kd s
  let unlike ← check.differs hash used
  let b ← adder.Role.Insts.CoreCmpPartialEqRole.eq self.role adder.Role.First
  if b
  then
    let (g, g1) := self.dealer_pair
    let (g2, g3) := theirs
    let i ← check.misses g g2 g1 g3
    ok (unlike ||| i)
  else
    let (g, g1) := theirs
    let (g2, g3) := self.dealer_pair
    let i ← check.misses g g2 g1 g3
    ok (unlike ||| i)

/-- [nunatak_stateless::party::verdict_hash]:
    Source: 'nunatak-stateless/src/party.rs' -/
def _root_.nunatak_stateless.party.verdict_hash
  (kd : Array Std.U8 64#usize) (pv : Array Std.U8 64#usize)
  (coins : Slice Std.U8) :
  Result (Array Std.U8 64#usize)
  := do
  let v := alloc.vec.Vec.with_capacity Std.U8 party.COINS_ROOM
  let s ← lift (Array.to_slice kd)
  let v1 ← code.fixed v s
  let s1 ← lift (Array.to_slice pv)
  let v2 ← code.fixed v1 s1
  let v3 ← code.string v2 coins
  let s2 ←
    lift (Array.to_slice
      (Array.make 7#usize [
        118#u8, 101#u8, 114#u8, 100#u8, 105#u8, 99#u8, 116#u8
        ]))
  let s3 := alloc.vec.Vec.deref v3
  oracle.view s2 s3

/-- [nunatak_stateless::party::{nunatak_stateless::party::Run}::other_proof_fails]:
    Source: 'nunatak-stateless/src/party.rs' -/
def _root_.nunatak_stateless.party.Run.other_proof_fails
  (self : party.Run) (keys1 : keys.Keys)
  (pair : (nunatak.field.Gf256 × nunatak.field.Gf256))
  (hash : Array Std.U8 64#usize) :
  Result Std.U64
  := do
  let v := self.other_coins
  let s := alloc.vec.Vec.deref v
  let expected ← party.verdict_hash keys1.kd self.other_view s
  let i ← check.differs hash expected
  let (g, g1) := pair
  let (g2, g3) := self.other_pair
  let i1 ← check.misses g g2 g1 g3
  ok (i ||| i1)

/-- [nunatak_stateless::party::read_verdict]:
    Source: 'nunatak-stateless/src/party.rs' -/
def _root_.nunatak_stateless.party.read_verdict
  (bytes1 : Slice Std.U8) :
  Result (core.result.Result ((nunatak.field.Gf256 × nunatak.field.Gf256) ×
    (Array Std.U8 64#usize)) Abort)
  := do
  let i ← 2#usize * check.FIELD_BYTES
  let (r, «at») ← link.read bytes1 0#usize i
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let r1 ← check.pair_from val
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let (r2, at1) ← link.read_view bytes1 «at»
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        let i1 := Slice.len bytes1
        if at1 != i1
        then ok (core.result.Result.Err Abort.Malformed)
        else ok (core.result.Result.Ok (val1, val2))
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          ((nunatak.field.Gf256 × nunatak.field.Gf256) × (Array Std.U8
          64#usize)) (core.convert.FromSame Abort) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        ((nunatak.field.Gf256 × nunatak.field.Gf256) × (Array Std.U8 64#usize))
        (core.convert.FromSame Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      ((nunatak.field.Gf256 × nunatak.field.Gf256) × (Array Std.U8 64#usize))
      (core.convert.FromSame Abort) residual

/-- [nunatak_stateless::party::{nunatak_stateless::party::Run}::verdicts]:
    Source: 'nunatak-stateless/src/party.rs' -/
def _root_.nunatak_stateless.party.Run.verdicts
  (self : party.Run) (keys1 : keys.Keys)
  (plain : Array (alloc.vec.Vec Std.U8) 3#usize) :
  Result ((core.result.Result Unit Abort) × party.Run)
  := do
  let (_, other) ← party.Run.other self
  let v ← Array.index_usize plain 0#usize
  let s := alloc.vec.Vec.deref v
  let r ← party.read_verdict s
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (pair, hash) := val
    let other_fails ← party.Run.other_proof_fails self keys1 pair hash
    let v1 ← Array.index_usize plain other
    let s1 := alloc.vec.Vec.deref v1
    let r1 ← party.read_verdict s1
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let (theirs, used) := val1
      let dealer_fails ← party.Run.dealer_proof_fails self keys1 theirs used
      let i ← lift (other_fails ||| dealer_fails)
      let b ← ct.open core.core.marker.CopyBool (i = 0#u64)
      if b
      then ok (core.result.Result.Ok (), self)
      else ok (core.result.Result.Err Abort.Proof, self)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame Abort) residual
      ok (r2, self)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame Abort) residual
    ok (r1, self)

/-- [nunatak_stateless::party::dealer_prover_view]:
    Source: 'nunatak-stateless/src/party.rs' -/
def _root_.nunatak_stateless.party.dealer_prover_view
  (v : Array Std.U8 64#usize) : Result (Array Std.U8 64#usize) := do
  let input ← code.number (alloc.vec.Vec.new Std.U8) 0#u32
  let s ← lift (Array.to_slice v)
  let input1 ← code.fixed input s
  let s1 ←
    lift (Array.to_slice
      (Array.make 6#usize [ 112#u8, 114#u8, 111#u8, 118#u8, 101#u8, 114#u8 ]))
  let s2 := alloc.vec.Vec.deref input1
  oracle.view s1 s2

/-- [nunatak_stateless::party::{nunatak_stateless::party::Run}::hear_dealer]:
    Source: 'nunatak-stateless/src/party.rs' -/
def _root_.nunatak_stateless.party.Run.hear_dealer
  (self : party.Run) (keys1 : keys.Keys) (bytes1 : Slice Std.U8)
  («at» : Std.Usize) :
  Result ((core.result.Result Unit Abort) × party.Run × Std.Usize)
  := do
  let e1 ← Array.index_usize self.parties 1#usize
  let e2 ← Array.index_usize self.parties 2#usize
  let dv ← party.dealer_prover_view self.top_view
  let b ← adder.Role.Insts.CoreCmpPartialEqRole.eq self.role adder.Role.First
  if b
  then
    let i ← check.COINS_LEN
    let (r, at1) ← link.read bytes1 «at» i
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 val
      let a ← Array.index_usize self.adder.rel adder.DEALER
      let r1 ← Array.index_usize a 0#usize
      let a1 ← Array.index_usize keys1.seeds e2
      let s := alloc.vec.Vec.deref v
      let r2 ← check.first r1 self.words a1 dv s
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        ok (core.result.Result.Ok (),
          { self with dealer_pair := val1, dealer_coins := v }, at1)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            Unit (core.convert.FromSame Abort) residual
        ok (r3, self, at1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame Abort) residual
      ok (r1, self, at1)
  else
    let a ← Array.index_usize self.adder.rel adder.DEALER
    let r ← Array.index_usize a 1#usize
    let len ← check.levels_bytes r self.words
    let (r1, at1) ← link.read bytes1 «at» len
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let a1 ← Array.index_usize self.adder.rel adder.DEALER
      let r2 ← Array.index_usize a1 1#usize
      let a2 ← Array.index_usize keys1.seeds e1
      let r3 ← check.second r2 self.words a2 self.dealer_salt dv val
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let (pair, coins) := val1
        ok (core.result.Result.Ok (),
          { self with dealer_pair := pair, dealer_coins := coins }, at1)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r4 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            Unit (core.convert.FromSame Abort) residual
        ok (r4, self, at1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame Abort) residual
      ok (r2, self, at1)

/-- [nunatak_stateless::party::proof_of]:
    Source: 'nunatak-stateless/src/party.rs' -/
def _root_.nunatak_stateless.party.proof_of (place : Std.Usize) : Result Std.Usize := do
  if place = 1#usize
  then ok adder.FIRST
  else ok adder.SECOND

/-- [nunatak_stateless::party::evaluator_prover_view]:
    Source: 'nunatak-stateless/src/party.rs' -/
def _root_.nunatak_stateless.party.evaluator_prover_view
  (place : Std.U32) (v : Array Std.U8 64#usize) (salt : Array Std.U8 32#usize)
  (top : Slice Std.U8) :
  Result (Array Std.U8 64#usize)
  := do
  let i ← 4#usize + 64#usize
  let i1 ← i + 32#usize
  let i2 ← i1 + 8#usize
  let i3 := Slice.len top
  let i4 ← i2 + i3
  let input := alloc.vec.Vec.with_capacity Std.U8 i4
  let input1 ← code.number input place
  let s ← lift (Array.to_slice v)
  let input2 ← code.fixed input1 s
  let s1 ← lift (Array.to_slice salt)
  let input3 ← code.fixed input2 s1
  let input4 ← code.string input3 top
  let s2 ←
    lift (Array.to_slice
      (Array.make 6#usize [ 112#u8, 114#u8, 111#u8, 118#u8, 101#u8, 114#u8 ]))
  let s3 := alloc.vec.Vec.deref input4
  let out ← oracle.view s2 s3
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) input4
  ok out

/-- [nunatak_stateless::party::{nunatak_stateless::party::Run}::hear_other]:
    Source: 'nunatak-stateless/src/party.rs' -/
def _root_.nunatak_stateless.party.Run.hear_other
  (self : party.Run) (keys1 : keys.Keys) (bytes1 : Slice Std.U8) :
  Result ((core.result.Result Unit Abort) × party.Run)
  := do
  let (_, other) ← party.Run.other self
  let which ← party.proof_of other
  let p ← adder.Adder.impl.plan self.adder
  let top_words ← p.top * self.words
  let (r, «at») ← link.read_words bytes1 0#usize top_words
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i := Slice.len bytes1
    let i1 ← 8#usize * top_words
    let i2 ← i - i1
    let (r1, _) ← link.read bytes1 «at» i2
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let s := alloc.vec.Vec.deref val
      let (b, a) ← adder.Adder.hear_top self.adder s
      if b
      then
        let i3 := Slice.len bytes1
        let v := alloc.vec.Vec.with_capacity Std.U8 i3
        let s1 := alloc.vec.Vec.deref val
        let v1 ← link.words_bytes s1 v
        let i4 ← lift (UScalar.cast .U32 other)
        let s2 := alloc.vec.Vec.deref v1
        let ov ← party.evaluator_prover_view i4 self.top_view self.salt s2
        let i5 ← Array.index_usize self.parties other
        let with_other ← Array.index_usize keys1.pair i5
        let a1 ← Array.index_usize a.rel which
        let r2 ← Array.index_usize a1 1#usize
        let r3 ← check.second r2 self.words with_other self.salt ov val1
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r3
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue val2 =>
          let (pair, coins) := val2
          ok (core.result.Result.Ok (),
            {
              self
                with
                adder := a,
                other_pair := pair,
                other_coins := coins,
                other_view := ov
            })
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r4 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              Unit (core.convert.FromSame Abort) residual
          ok (r4, { self with adder := a })
      else
        ok (core.result.Result.Err Abort.Malformed, { self with adder := a })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame Abort) residual
      ok (r2, self)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame Abort) residual
    ok (r1, self)

/-- [nunatak_stateless::party::read_tag_into]:
    Source: 'nunatak-stateless/src/party.rs' -/
def _root_.nunatak_stateless.party.read_tag_into
  (bytes1 : Slice Std.U8) («at» : Std.Usize)
  (out : alloc.vec.Vec (Array Std.U32 9#usize)) :
  Result ((core.result.Result Unit Abort) × Std.Usize × (alloc.vec.Vec (Array
    Std.U32 9#usize)))
  := do
  let (r, at1) ← party.read_tag bytes1 «at»
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let out1 ← alloc.vec.Vec.push out val
    ok (core.result.Result.Ok (), at1, out1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame Abort) residual
    ok (r1, at1, out)

/-- [nunatak_stateless::party::read_tags]: loop body 0:
    Source: 'nunatak-stateless/src/party.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.party.read_tags_loop.body
  (bytes1 : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  («at» : Std.Usize) (out : alloc.vec.Vec (Array Std.U32 9#usize)) (ok1 : Bool)
  (why : Abort) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize ×
    (alloc.vec.Vec (Array Std.U32 9#usize)) × Bool × Abort) (Std.Usize ×
    (alloc.vec.Vec (Array Std.U32 9#usize)) × Bool × Abort))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done («at», out, ok1, why))
  | some _ =>
    if ok1
    then
      let (step, at1, out1) ← party.read_tag_into bytes1 «at» out
      match step with
      | core.result.Result.Ok _ => ok (cont (iter1, at1, out1, true, why))
      | core.result.Result.Err e => ok (cont (iter1, at1, out1, false, e))
    else ok (cont (iter1, «at», out, false, why))

/-- [nunatak_stateless::party::read_tags]: loop 0:
    Source: 'nunatak-stateless/src/party.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.party.read_tags_loop
  (iter : core.ops.range.Range Std.Usize) (bytes1 : Slice Std.U8)
  («at» : Std.Usize) (out : alloc.vec.Vec (Array Std.U32 9#usize)) (ok1 : Bool)
  (why : Abort) :
  Result (Std.Usize × (alloc.vec.Vec (Array Std.U32 9#usize)) × Bool × Abort)
  := do
  loop
    (fun (iter1, at1, out1, ok2, why1) => party.read_tags_loop.body bytes1
      iter1 at1 out1 ok2 why1)
    (iter, «at», out, ok1, why)

/-- [nunatak_stateless::party::read_tags]:
    Source: 'nunatak-stateless/src/party.rs' -/
def _root_.nunatak_stateless.party.read_tags
  (bytes1 : Slice Std.U8) («at» : Std.Usize) (count : Std.Usize) :
  Result ((core.result.Result (alloc.vec.Vec (Array Std.U32 9#usize)) Abort) ×
    Std.Usize)
  := do
  let out := alloc.vec.Vec.with_capacity (Array Std.U32 9#usize) count
  let (at1, out1, ok1, why) ←
    party.read_tags_loop { start := 0#usize, «end» := count } bytes1 «at» out
      true Abort.Malformed
  if ok1
  then ok (core.result.Result.Ok out1, at1)
  else
    let _ ←
      alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize
        9#usize (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes))
        out1
    ok (core.result.Result.Err why, at1)

/-- [nunatak_stateless::party::{nunatak_stateless::party::Run}::hear_proofs]:
    Source: 'nunatak-stateless/src/party.rs' -/
def _root_.nunatak_stateless.party.Run.hear_proofs
  (self : party.Run) (keys1 : keys.Keys)
  (plain : Array (alloc.vec.Vec Std.U8) 3#usize) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) Abort) × party.Run)
  := do
  let (_, other) ← party.Run.other self
  let v ← Array.index_usize plain other
  let s := alloc.vec.Vec.deref v
  let (r, self1) ← party.Run.hear_other self keys1 s
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let v1 ← Array.index_usize plain 0#usize
    let s1 := alloc.vec.Vec.deref v1
    let (r1, self2, «at») ← party.Run.hear_dealer self1 keys1 s1 0#usize
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let v2 ← Array.index_usize plain 0#usize
      let s2 := alloc.vec.Vec.deref v2
      let (r2, at1) ← link.read_key s2 «at»
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let b ←
          link.Kind.Insts.CoreCmpPartialEqKind.eq self2.session.kind
            link.Kind.Attempts
        if b
        then
          let i := alloc.vec.Vec.len self2.session.items
          let i1 ← 6#usize * i
          let i2 := alloc.vec.Vec.len self2.nonces
          let i3 ← 5#usize * i2
          let count ← i1 + i3
          let v3 ← Array.index_usize plain 0#usize
          let s3 := alloc.vec.Vec.deref v3
          let (r3, at2) ← party.read_tags s3 at1 count
          let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
          match cf3 with
          | core.ops.control_flow.ControlFlow.Continue val1 =>
            let v4 ← Array.index_usize plain 0#usize
            let i4 := alloc.vec.Vec.len v4
            if at2 != i4
            then
              ok (core.result.Result.Err Abort.Malformed,
                { self2 with eta_mac := val, dealer_tags := val1 })
            else
              let out := alloc.vec.Vec.with_capacity Std.U8 party.COINS_ROOM
              let a ← check.pair_bytes self2.dealer_pair
              let s4 ← lift (Array.to_slice a)
              let out1 ←
                alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s4
              let v5 := self2.dealer_coins
              let s5 := alloc.vec.Vec.deref v5
              let a1 ← party.coins_used keys1.kd s5
              let s6 ← lift (Array.to_slice a1)
              let out2 ←
                alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 s6
              ok (core.result.Result.Ok out2,
                { self2 with eta_mac := val, dealer_tags := val1 })
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r4 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
            ok (r4, { self2 with eta_mac := val })
        else
          let v3 ← Array.index_usize plain 0#usize
          let i := alloc.vec.Vec.len v3
          if at1 != i
          then
            ok (core.result.Result.Err Abort.Malformed,
              { self2 with eta_mac := val })
          else
            let out := alloc.vec.Vec.with_capacity Std.U8 party.COINS_ROOM
            let a ← check.pair_bytes self2.dealer_pair
            let s3 ← lift (Array.to_slice a)
            let out1 ←
              alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s3
            let v4 := self2.dealer_coins
            let s4 := alloc.vec.Vec.deref v4
            let a1 ← party.coins_used keys1.kd s4
            let s5 ← lift (Array.to_slice a1)
            let out2 ←
              alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 s5
            ok (core.result.Result.Ok out2, { self2 with eta_mac := val })
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
        ok (r3, self2)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
      ok (r2, self2)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
    ok (r1, self1)

/-- [nunatak_stateless::party::hashes_set]:
    Source: 'nunatak-stateless/src/party.rs' -/
def _root_.nunatak_stateless.party.hashes_set
  (keys1 : keys.Keys) (session : link.Session) (peer : Std.Usize) :
  Result Bool
  := do
  let b ←
    link.Kind.Insts.CoreCmpPartialEqKind.eq session.kind link.Kind.Attempts
  if b
  then
    let a ← Array.index_usize keys1.names peer
    core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 a link.UNNAMED
  else ok false

/-- [nunatak_stateless::party::set_hash]:
    Source: 'nunatak-stateless/src/party.rs' -/
def _root_.nunatak_stateless.party.set_hash
  (v : Array Std.U8 64#usize) (set : Slice (Array Std.U32 9#usize)) :
  Result (Array Std.U8 64#usize)
  := do
  let i ← nunatak.tags.TAG_BYTES
  let i1 ← tags.LASTING
  let i2 ← i * i1
  let i3 ← 64#usize + i2
  let v1 := alloc.vec.Vec.with_capacity Std.U8 i3
  let s ← lift (Array.to_slice v)
  let v2 ← code.fixed v1 s
  let v3 ← keys.put_tags set v2
  let s1 ←
    lift (Array.to_slice
      (Array.make 8#usize [
        104#u8, 101#u8, 108#u8, 100#u8, 45#u8, 115#u8, 101#u8, 116#u8
        ]))
  let s2 := alloc.vec.Vec.deref v3
  oracle.view s1 s2

/-- [nunatak_stateless::party::{nunatak_stateless::party::Run}::put_set_hash]:
    Source: 'nunatak-stateless/src/party.rs' -/
def _root_.nunatak_stateless.party.Run.put_set_hash
  (self : party.Run) (keys1 : keys.Keys) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let (shown, _) ← party.Run.other self
  let dealer ← Array.index_usize self.parties 0#usize
  let b ← party.hashes_set keys1 self.session dealer
  if b
  then
    let a ← Array.index_usize keys1.key_tags shown
    let v ← Array.index_usize a dealer
    let s := alloc.vec.Vec.deref v
    let a1 ← party.set_hash self.view s
    let s1 ← lift (Array.to_slice a1)
    alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s1
  else ok out

/-- [nunatak_stateless::party::place]:
    Source: 'nunatak-stateless/src/party.rs' -/
def _root_.nunatak_stateless.party.place (role : adder.Role) : Result Std.Usize := do
  adder.role_place role

/-- [nunatak_stateless::party::plane_bytes]:
    Source: 'nunatak-stateless/src/party.rs' -/
def _root_.nunatak_stateless.party.plane_bytes
  (words : alloc.vec.Vec Std.U64) (more : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := alloc.vec.Vec.len words
  let i1 ← 8#usize * i
  let i2 ← i1 + more
  let out := alloc.vec.Vec.with_capacity Std.U8 i2
  let s := alloc.vec.Vec.deref words
  let out1 ← link.words_bytes s out
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes) words
  ok out1

/-- [nunatak_stateless::party::{nunatak_stateless::party::Run}::proof_round]:
    Source: 'nunatak-stateless/src/party.rs' -/
def _root_.nunatak_stateless.party.Run.proof_round
  (self : party.Run) (keys1 : keys.Keys) :
  Result ((core.result.Result ((alloc.vec.Vec Std.U8) × (alloc.vec.Vec Std.U8))
    Abort) × party.Run)
  := do
  let e1 ← Array.index_usize self.parties 1#usize
  let e2 ← Array.index_usize self.parties 2#usize
  let first ←
    adder.Role.Insts.CoreCmpPartialEqRole.eq self.role adder.Role.First
  let (v, a) ← adder.Adder.top self.adder self.view
  let v1 ← party.plane_bytes v 0#usize
  let i ← party.place self.role
  let me ← lift (UScalar.cast .U32 i)
  let s := alloc.vec.Vec.deref v1
  let pv ← party.evaluator_prover_view me self.view self.salt s
  let which ← if first
              then ok adder.FIRST
              else ok adder.SECOND
  let with_dealer ←
    if first
    then Array.index_usize keys1.seeds e2
    else Array.index_usize keys1.seeds e1
  let with_other ←
    if first
    then Array.index_usize keys1.pair e2
    else Array.index_usize keys1.pair e1
  let a1 ← Array.index_usize a.rel which
  let r ← Array.index_usize a1 0#usize
  let a2 ← Array.index_usize a.rel which
  let r1 ← Array.index_usize a2 1#usize
  let r2 ← check.prove r r1 self.words with_dealer with_other self.salt pv
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r2
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i1 := alloc.vec.Vec.len v1
    let v2 := val.levels
    let i2 := alloc.vec.Vec.len v2
    let i3 ← i1 + i2
    let to_other := alloc.vec.Vec.with_capacity Std.U8 i3
    let s1 := alloc.vec.Vec.deref v1
    let to_other1 ←
      alloc.vec.Vec.extend_from_slice core.clone.CloneU8 to_other s1
    let s2 := alloc.vec.Vec.deref v2
    let to_other2 ←
      alloc.vec.Vec.extend_from_slice core.clone.CloneU8 to_other1 s2
    let to_dealer := alloc.vec.Vec.with_capacity Std.U8 party.COINS_ROOM
    let s3 ← lift (Array.to_slice pv)
    let to_dealer1 ←
      alloc.vec.Vec.extend_from_slice core.clone.CloneU8 to_dealer s3
    let v3 := val.coins
    let s4 := alloc.vec.Vec.deref v3
    let to_dealer2 ←
      alloc.vec.Vec.extend_from_slice core.clone.CloneU8 to_dealer1 s4
    let to_dealer3 ←
      party.Run.put_set_hash { self with adder := a, top_view := self.view }
        keys1 to_dealer2
    ok (core.result.Result.Ok (to_other2, to_dealer3),
      { self with adder := a, top_view := self.view })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r3 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        ((alloc.vec.Vec Std.U8) × (alloc.vec.Vec Std.U8))
        (core.convert.FromSame Abort) residual
    ok (r3, { self with adder := a, top_view := self.view })

/-- [nunatak_stateless::party::{nunatak_stateless::party::Run}::record_roundings]: loop body 1:
    Source: 'nunatak-stateless/src/party.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.party.Run.record_roundings_loop0_loop0.body
  (h : Slice Std.U32) (i : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (g : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done g)
  | some c =>
    let i1 ← params.NONCE_LEN * i
    let i2 ← i1 + c
    let i3 ← Slice.index_usize h i2
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U8) g
        c
    let i4 ← lift (UScalar.cast .U8 i3)
    let g1 := index_mut_back i4
    ok (cont (iter1, g1))

/-- [nunatak_stateless::party::{nunatak_stateless::party::Run}::record_roundings]: loop 1:
    Source: 'nunatak-stateless/src/party.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.party.Run.record_roundings_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (h : Slice Std.U32) (i : Std.Usize)
  (g : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, g1) => party.Run.record_roundings_loop0_loop0.body h i iter1
      g1)
    (iter, g)

/-- [nunatak_stateless::party::{nunatak_stateless::party::Run}::record_roundings]: loop body 0:
    Source: 'nunatak-stateless/src/party.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.party.Run.record_roundings_loop0.body
  (v : alloc.vec.Vec (Std.U32 × Std.U32)) (h : Slice Std.U32)
  (iter : core.ops.range.Range Std.Usize) (v1 : alloc.vec.Vec link.Fact) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    link.Fact)) (alloc.vec.Vec link.Fact))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v1)
  | some i =>
    let g ← alloc.vec.from_elem core.clone.CloneU8 0#u8 params.NONCE_LEN
    let g1 ←
      party.Run.record_roundings_loop0_loop0
        { start := 0#usize, «end» := params.NONCE_LEN } h i g
    let (nu, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.U32 ×
        Std.U32)) v i
    let v2 ← alloc.vec.Vec.push v1 (link.Fact.Rounding nu g1)
    ok (cont (iter1, v2))

/-- [nunatak_stateless::party::{nunatak_stateless::party::Run}::record_roundings]: loop 0:
    Source: 'nunatak-stateless/src/party.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.party.Run.record_roundings_loop0
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Std.U32 × Std.U32)) (v1 : alloc.vec.Vec link.Fact)
  (h : Slice Std.U32) :
  Result (alloc.vec.Vec link.Fact)
  := do
  loop
    (fun (iter1, v2) => party.Run.record_roundings_loop0.body v h iter1 v2)
    (iter, v1)

/-- [nunatak_stateless::party::{nunatak_stateless::party::Run}::record_roundings]:
    Source: 'nunatak-stateless/src/party.rs' -/
def _root_.nunatak_stateless.party.Run.record_roundings
  (self : party.Run) (h : Slice Std.U32) : Result party.Run := do
  let i := alloc.vec.Vec.len self.session.items
  let v ←
    party.Run.record_roundings_loop0 { start := 0#usize, «end» := i }
      self.session.items self.report h
  ok { self with report := v }

/-- [nunatak_stateless::party::{nunatak_stateless::party::Run}::open_bytes]:
    Source: 'nunatak-stateless/src/party.rs' -/
def _root_.nunatak_stateless.party.Run.open_bytes
  (self : party.Run) (e : Std.Usize) :
  Result ((alloc.vec.Vec Std.U8) × party.Run)
  := do
  let (v, a) ← adder.Adder.open self.adder e self.view
  let v1 ← party.plane_bytes v 0#usize
  ok (v1, { self with adder := a })

/-- [nunatak_stateless::party::{nunatak_stateless::party::Run}::receive_dealt]:
    Source: 'nunatak-stateless/src/party.rs' -/
def _root_.nunatak_stateless.party.Run.receive_dealt
  (self : party.Run) (bytes1 : Slice Std.U8) :
  Result ((core.result.Result Unit Abort) × party.Run)
  := do
  let r ← party.words_of bytes1
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let a ← adder.Adder.receive self.adder val
    if a.malformed
    then ok (core.result.Result.Err Abort.Malformed, { self with adder := a })
    else ok (core.result.Result.Ok (), { self with adder := a })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame Abort) residual
    ok (r1, self)

/-- [nunatak_stateless::party::{nunatak_stateless::party::Run}::evaluator_round]:
    Source: 'nunatak-stateless/src/party.rs' -/
def _root_.nunatak_stateless.party.Run.evaluator_round
  (self : party.Run) (keys1 : keys.Keys)
  (plain : Array (alloc.vec.Vec Std.U8) 3#usize) (sent : Array Std.U8 64#usize)
  :
  Result ((core.result.Result ((Array (alloc.vec.Vec Std.U8) 3#usize) × (Array
    Bool 3#usize)) Abort) × party.Run)
  := do
  let (_, other) ← party.Run.other self
  let first ←
    adder.Role.Insts.CoreCmpPartialEqRole.eq self.role adder.Role.First
  let attempts ←
    link.Kind.Insts.CoreCmpPartialEqKind.eq self.session.kind
      link.Kind.Attempts
  let due := Array.repeat 3#usize false
  if self.round = 0#usize
  then
    if first
    then
      let a ← adder.Adder.deal_round self.adder sent
      if a.malformed
      then
        ok (core.result.Result.Err Abort.Malformed, { self with adder := a })
      else
        let (v, self1) ← party.Run.open_bytes { self with adder := a } 1#usize
        massert (other < 3#usize)
        let (v1, index_mut_back) ←
          Array.index_mut_usize
            (Array.make 3#usize [
              alloc.vec.Vec.new Std.U8, alloc.vec.Vec.new Std.U8,
              alloc.vec.Vec.new Std.U8
              ]) other
        let out := index_mut_back v1
        let out1 ← Array.update out other v
        let due1 ← Array.update due other true
        ok (core.result.Result.Ok (out1, due1), self1)
    else
      let v ← Array.index_usize plain 0#usize
      let s := alloc.vec.Vec.deref v
      let (r, self1) ← party.Run.receive_dealt self s
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let a ← adder.Adder.deal_round self1.adder sent
        if a.malformed
        then
          ok (core.result.Result.Err Abort.Malformed,
            { self1 with adder := a })
        else
          let b ← adder.Adder.all_taken a
          if b
          then
            let (v1, self2) ←
              party.Run.open_bytes { self1 with adder := a } 1#usize
            massert (other < 3#usize)
            let (v2, index_mut_back) ←
              Array.index_mut_usize
                (Array.make 3#usize [
                  alloc.vec.Vec.new Std.U8, alloc.vec.Vec.new Std.U8,
                  alloc.vec.Vec.new Std.U8
                  ]) other
            let out := index_mut_back v2
            let out1 ← Array.update out other v1
            let due1 ← Array.update due other true
            ok (core.result.Result.Ok (out1, due1), self2)
          else
            ok (core.result.Result.Err Abort.Malformed,
              { self1 with adder := a })
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r1 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            ((Array (alloc.vec.Vec Std.U8) 3#usize) × (Array Bool 3#usize))
            (core.convert.FromSame Abort) residual
        ok (r1, self1)
  else
    if self.round <= self.exchanges
    then
      if first
      then
        let a ← adder.Adder.deal_products self.adder self.round
        let v ← Array.index_usize plain other
        let s := alloc.vec.Vec.deref v
        let r ← party.words_of s
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf with
        | core.ops.control_flow.ControlFlow.Continue val =>
          let s1 := alloc.vec.Vec.deref val
          let (b, a1) ← adder.Adder.hear a self.round s1
          if b
          then
            if a1.malformed
            then
              ok (core.result.Result.Err Abort.Malformed,
                { self with adder := a1 })
            else
              if self.round < self.exchanges
              then
                let i ← self.round + 1#usize
                let (v1, self1) ←
                  party.Run.open_bytes { self with adder := a1 } i
                massert (other < 3#usize)
                let (v2, index_mut_back) ←
                  Array.index_mut_usize
                    (Array.make 3#usize [
                      alloc.vec.Vec.new Std.U8, alloc.vec.Vec.new Std.U8,
                      alloc.vec.Vec.new Std.U8
                      ]) other
                let out := index_mut_back v2
                let out1 ← Array.update out other v1
                let due1 ← Array.update due other true
                ok (core.result.Result.Ok (out1, due1), self1)
              else
                let (r1, self1) ←
                  party.Run.proof_round { self with adder := a1 } keys1
                let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
                match cf1 with
                | core.ops.control_flow.ControlFlow.Continue val1 =>
                  let (to_other, to_dealer) := val1
                  massert (other < 3#usize)
                  let (v1, index_mut_back) ←
                    Array.index_mut_usize
                      (Array.make 3#usize [
                        alloc.vec.Vec.new Std.U8, alloc.vec.Vec.new Std.U8,
                        alloc.vec.Vec.new Std.U8
                        ]) other
                  let out := index_mut_back v1
                  let out1 ← Array.update out other to_other
                  massert (0#usize < 3#usize)
                  let (v2, index_mut_back1) ←
                    Array.index_mut_usize out1 0#usize
                  let out2 := index_mut_back1 v2
                  let out3 ← Array.update out2 0#usize to_dealer
                  let due1 ←
                    Array.update (Array.make 3#usize [ true, false, false ] :
                      Array Bool 3#usize) other true
                  ok (core.result.Result.Ok (out3, due1), self1)
                | core.ops.control_flow.ControlFlow.Break residual =>
                  let r2 ←
                    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                      ((Array (alloc.vec.Vec Std.U8) 3#usize) × (Array Bool
                      3#usize)) (core.convert.FromSame Abort) residual
                  ok (r2, self1)
          else
            ok (core.result.Result.Err Abort.Malformed,
              { self with adder := a1 })
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r1 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              ((Array (alloc.vec.Vec Std.U8) 3#usize) × (Array Bool 3#usize))
              (core.convert.FromSame Abort) residual
          ok (r1, { self with adder := a })
      else
        let v ← Array.index_usize plain 0#usize
        let s := alloc.vec.Vec.deref v
        let (r, self1) ← party.Run.receive_dealt self s
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          let a ← adder.Adder.deal_products self1.adder self.round
          let v1 ← Array.index_usize plain other
          let s1 := alloc.vec.Vec.deref v1
          let r1 ← party.words_of s1
          let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
          match cf1 with
          | core.ops.control_flow.ControlFlow.Continue val =>
            let s2 := alloc.vec.Vec.deref val
            let (b, a1) ← adder.Adder.hear a self.round s2
            if b
            then
              if a1.malformed
              then
                ok (core.result.Result.Err Abort.Malformed,
                  { self1 with adder := a1 })
              else
                let b1 ← adder.Adder.all_taken a1
                if b1
                then
                  if self.round < self.exchanges
                  then
                    let i ← self.round + 1#usize
                    let (v2, self2) ←
                      party.Run.open_bytes { self1 with adder := a1 } i
                    massert (other < 3#usize)
                    let (v3, index_mut_back) ←
                      Array.index_mut_usize
                        (Array.make 3#usize [
                          alloc.vec.Vec.new Std.U8, alloc.vec.Vec.new Std.U8,
                          alloc.vec.Vec.new Std.U8
                          ]) other
                    let out := index_mut_back v3
                    let out1 ← Array.update out other v2
                    let due1 ← Array.update due other true
                    ok (core.result.Result.Ok (out1, due1), self2)
                  else
                    let (r2, self2) ←
                      party.Run.proof_round { self1 with adder := a1 } keys1
                    let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
                    match cf2 with
                    | core.ops.control_flow.ControlFlow.Continue val1 =>
                      let (to_other, to_dealer) := val1
                      massert (other < 3#usize)
                      let (v2, index_mut_back) ←
                        Array.index_mut_usize
                          (Array.make 3#usize [
                            alloc.vec.Vec.new Std.U8, alloc.vec.Vec.new Std.U8,
                            alloc.vec.Vec.new Std.U8
                            ]) other
                      let out := index_mut_back v2
                      let out1 ← Array.update out other to_other
                      massert (0#usize < 3#usize)
                      let (v3, index_mut_back1) ←
                        Array.index_mut_usize out1 0#usize
                      let out2 := index_mut_back1 v3
                      let out3 ← Array.update out2 0#usize to_dealer
                      let due1 ←
                        Array.update (Array.make 3#usize [ true, false, false ]
                          : Array Bool 3#usize) other true
                      ok (core.result.Result.Ok (out3, due1), self2)
                    | core.ops.control_flow.ControlFlow.Break residual =>
                      let r3 ←
                        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                          ((Array (alloc.vec.Vec Std.U8) 3#usize) × (Array Bool
                          3#usize)) (core.convert.FromSame Abort) residual
                      ok (r3, self2)
                else
                  ok (core.result.Result.Err Abort.Malformed,
                    { self1 with adder := a1 })
            else
              ok (core.result.Result.Err Abort.Malformed,
                { self1 with adder := a1 })
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r2 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                ((Array (alloc.vec.Vec Std.U8) 3#usize) × (Array Bool 3#usize))
                (core.convert.FromSame Abort) residual
            ok (r2, { self1 with adder := a })
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r1 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              ((Array (alloc.vec.Vec Std.U8) 3#usize) × (Array Bool 3#usize))
              (core.convert.FromSame Abort) residual
          ok (r1, self1)
    else
      let i ← self.exchanges + 1#usize
      if self.round = i
      then
        let (r, self1) ← party.Run.hear_proofs self keys1 plain
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf with
        | core.ops.control_flow.ControlFlow.Continue val =>
          massert (other < 3#usize)
          let (v, index_mut_back) ←
            Array.index_mut_usize
              (Array.make 3#usize [
                alloc.vec.Vec.new Std.U8, alloc.vec.Vec.new Std.U8,
                alloc.vec.Vec.new Std.U8
                ]) other
          let out := index_mut_back v
          let out1 ← Array.update out other val
          let due1 ← Array.update due other true
          ok (core.result.Result.Ok (out1, due1), self1)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r1 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              ((Array (alloc.vec.Vec Std.U8) 3#usize) × (Array Bool 3#usize))
              (core.convert.FromSame Abort) residual
          ok (r1, self1)
      else
        let i1 ← self.exchanges + 2#usize
        if self.round = i1
        then
          let (r, self1) ← party.Run.verdicts self keys1 plain
          let cf ← core.result.Result.Insts.CoreOpsTry.branch r
          match cf with
          | core.ops.control_flow.ControlFlow.Continue _ =>
            let v ← adder.Adder.eta_halves self1.adder
            let halves ← party.plane_bytes v link.MAC_BYTES
            let s ← lift (Array.to_slice self1.eta_mac)
            let halves1 ←
              alloc.vec.Vec.extend_from_slice core.clone.CloneU8 halves s
            massert (other < 3#usize)
            let (v1, index_mut_back) ←
              Array.index_mut_usize
                (Array.make 3#usize [
                  alloc.vec.Vec.new Std.U8, alloc.vec.Vec.new Std.U8,
                  alloc.vec.Vec.new Std.U8
                  ]) other
            let out := index_mut_back v1
            let out1 ← Array.update out other halves1
            let due1 ← Array.update due other true
            ok (core.result.Result.Ok (out1, due1), self1)
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r1 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                ((Array (alloc.vec.Vec Std.U8) 3#usize) × (Array Bool 3#usize))
                (core.convert.FromSame Abort) residual
            ok (r1, self1)
        else
          let i2 ← self.exchanges + 3#usize
          if self.round = i2
          then
            let v ← Array.index_usize plain other
            let s := alloc.vec.Vec.deref v
            let (r, self1) ← party.Run.unmask self keys1 s
            let cf ← core.result.Result.Insts.CoreOpsTry.branch r
            match cf with
            | core.ops.control_flow.ControlFlow.Continue val =>
              if attempts
              then
                let s1 := alloc.vec.Vec.deref val
                let self2 ← party.Run.prepare_attempts self1 keys1 s1
                if first
                then
                  ok (core.result.Result.Ok
                    (Array.make 3#usize [
                       alloc.vec.Vec.new Std.U8, alloc.vec.Vec.new Std.U8,
                       alloc.vec.Vec.new Std.U8
                       ], due), self2)
                else
                  let v1 ← party.Run.step_six self2 keys1
                  massert (1#usize < 3#usize)
                  let (v2, index_mut_back) ←
                    Array.index_mut_usize
                      (Array.make 3#usize [
                        alloc.vec.Vec.new Std.U8, alloc.vec.Vec.new Std.U8,
                        alloc.vec.Vec.new Std.U8
                        ]) 1#usize
                  let out := index_mut_back v2
                  let out1 ← Array.update out 1#usize v1
                  let due1 ← Array.update due 1#usize true
                  ok (core.result.Result.Ok (out1, due1), self2)
              else
                let s1 := alloc.vec.Vec.deref val
                let self2 ← party.Run.record_roundings self1 s1
                ok (core.result.Result.Ok
                  (Array.make 3#usize [
                     alloc.vec.Vec.new Std.U8, alloc.vec.Vec.new Std.U8,
                     alloc.vec.Vec.new Std.U8
                     ], due), { self2 with done := true })
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r1 ←
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  ((Array (alloc.vec.Vec Std.U8) 3#usize) × (Array Bool
                  3#usize)) (core.convert.FromSame Abort) residual
              ok (r1, self1)
          else
            if attempts
            then
              let i3 ← self.exchanges + 4#usize
              if self.round = i3
              then
                if first
                then
                  let v ← Array.index_usize plain 2#usize
                  let s := alloc.vec.Vec.deref v
                  let (r, self1) ← party.Run.step_seven self keys1 s
                  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
                  match cf with
                  | core.ops.control_flow.ControlFlow.Continue val =>
                    massert (2#usize < 3#usize)
                    let (v1, index_mut_back) ←
                      Array.index_mut_usize
                        (Array.make 3#usize [
                          alloc.vec.Vec.new Std.U8, alloc.vec.Vec.new Std.U8,
                          alloc.vec.Vec.new Std.U8
                          ]) 2#usize
                    let out := index_mut_back v1
                    let out1 ← Array.update out 2#usize val
                    let due1 ← Array.update due 2#usize true
                    ok (core.result.Result.Ok (out1, due1), self1)
                  | core.ops.control_flow.ControlFlow.Break residual =>
                    let r1 ←
                      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                        ((Array (alloc.vec.Vec Std.U8) 3#usize) × (Array Bool
                        3#usize)) (core.convert.FromSame Abort) residual
                    ok (r1, self1)
                else
                  ok (core.result.Result.Ok
                    (Array.make 3#usize [
                       alloc.vec.Vec.new Std.U8, alloc.vec.Vec.new Std.U8,
                       alloc.vec.Vec.new Std.U8
                       ], due), self)
              else
                let i4 ← self.exchanges + 5#usize
                if self.round = i4
                then
                  if first
                  then
                    ok (core.result.Result.Ok
                      (Array.make 3#usize [
                         alloc.vec.Vec.new Std.U8, alloc.vec.Vec.new Std.U8,
                         alloc.vec.Vec.new Std.U8
                         ], due), self)
                  else
                    let v ← Array.index_usize plain 1#usize
                    let s := alloc.vec.Vec.deref v
                    let (r, self1) ← party.Run.step_eight self keys1 s
                    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
                    match cf with
                    | core.ops.control_flow.ControlFlow.Continue val =>
                      massert (1#usize < 3#usize)
                      let (v1, index_mut_back) ←
                        Array.index_mut_usize
                          (Array.make 3#usize [
                            alloc.vec.Vec.new Std.U8, alloc.vec.Vec.new Std.U8,
                            alloc.vec.Vec.new Std.U8
                            ]) 1#usize
                      let out := index_mut_back v1
                      let out1 ← Array.update out 1#usize val
                      let due1 ← Array.update due 1#usize true
                      ok (core.result.Result.Ok (out1, due1),
                        { self1 with done := true })
                    | core.ops.control_flow.ControlFlow.Break residual =>
                      let r1 ←
                        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                          ((Array (alloc.vec.Vec Std.U8) 3#usize) × (Array Bool
                          3#usize)) (core.convert.FromSame Abort) residual
                      ok (r1, self1)
                else
                  let i5 ← self.exchanges + 6#usize
                  if self.round = i5
                  then
                    if first
                    then
                      let v ← Array.index_usize plain 2#usize
                      let s := alloc.vec.Vec.deref v
                      let (r, self1) ← party.Run.step_nine self keys1 s
                      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
                      match cf with
                      | core.ops.control_flow.ControlFlow.Continue _ =>
                        ok (core.result.Result.Ok
                          (Array.make 3#usize [
                             alloc.vec.Vec.new Std.U8, alloc.vec.Vec.new
                             Std.U8, alloc.vec.Vec.new Std.U8
                             ], due), { self1 with done := true })
                      | core.ops.control_flow.ControlFlow.Break residual =>
                        let r1 ←
                          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                            ((Array (alloc.vec.Vec Std.U8) 3#usize) × (Array
                            Bool 3#usize)) (core.convert.FromSame Abort)
                            residual
                        ok (r1, self1)
                    else
                      ok (core.result.Result.Ok
                        (Array.make 3#usize [
                           alloc.vec.Vec.new Std.U8, alloc.vec.Vec.new Std.U8,
                           alloc.vec.Vec.new Std.U8
                           ], due), self)
                  else ok (core.result.Result.Err Abort.Order, self)
            else ok (core.result.Result.Err Abort.Order, self)

/-- [nunatak_stateless::party::{nunatak_stateless::party::Run}::dealer_verdict]:
    Source: 'nunatak-stateless/src/party.rs' -/
def _root_.nunatak_stateless.party.Run.dealer_verdict
  (self : party.Run) (keys1 : keys.Keys) (bytes1 : Slice Std.U8)
  (which : Std.Usize) («from» : Std.Usize) (seed : Std.Usize) :
  Result (core.result.Result (alloc.vec.Vec Std.U8) Abort)
  := do
  let b ← party.hashes_set keys1 self.session «from»
  let hash_len ← if b
                 then ok 64#usize
                 else ok 0#usize
  let (r, «at») ← link.read_view bytes1 0#usize
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i ← check.COINS_LEN
    let (r1, at1) ← link.read bytes1 «at» i
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 val1
      let (r2, at2) ← link.read bytes1 at1 hash_len
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let i1 := Slice.len bytes1
        if at2 != i1
        then ok (core.result.Result.Err Abort.Malformed)
        else
          let a ← Array.index_usize self.adder.rel which
          let r3 ← Array.index_usize a 0#usize
          let a1 ← Array.index_usize keys1.seeds seed
          let s := alloc.vec.Vec.deref v
          let r4 ← check.first r3 self.words a1 val s
          let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r4
          match cf3 with
          | core.ops.control_flow.ControlFlow.Continue val2 =>
            let out := alloc.vec.Vec.with_capacity Std.U8 party.COINS_ROOM
            let a2 ← check.pair_bytes val2
            let s1 ← lift (Array.to_slice a2)
            let out1 ←
              alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s1
            let s2 := alloc.vec.Vec.deref v
            let a3 ← party.verdict_hash keys1.kd val s2
            let s3 ← lift (Array.to_slice a3)
            let out2 ←
              alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 s3
            ok (core.result.Result.Ok out2)
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual

/-- [nunatak_stateless::party::tags_plus]:
    Source: 'nunatak-stateless/src/party.rs' -/
def _root_.nunatak_stateless.party.tags_plus
  (a : Array Std.U32 9#usize) (b : Array Std.U32 9#usize) :
  Result (Array Std.U32 9#usize)
  := do
  nunatak.tags.plus a b

/-- [nunatak_stateless::party::{nunatak_stateless::party::Run}::dealer_tags_for]: loop body 1:
    Source: 'nunatak-stateless/src/party.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.party.Run.dealer_tags_for_loop0_loop0.body
  (a : Array Std.U8 64#usize)
  (v : alloc.vec.Vec (Array (alloc.vec.Vec Std.U32) 4#usize))
  (a1 : Array Std.U8 64#usize) (a2 : Array (Array Std.U8 32#usize) 4#usize)
  (prover : Std.Usize) (verifier : Std.Usize) (chi : nunatak.tags.Chi)
  (i : Std.Usize) (code1 : alloc.vec.Vec Std.U8)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some p =>
    let a3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
        (alloc.vec.Vec Std.U32) 4#usize)) v i
    let v1 ← Array.index_usize a3 verifier
    let s := alloc.vec.Vec.deref v1
    let low ← party.poly s p
    let i1 ← 5#usize + p
    let s1 := alloc.vec.Vec.deref low
    let t ← tags.poly_tag chi i1 s1
    let _ ←
      alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes) low
    let a4 ← Array.index_usize a2 prover
    let s2 := alloc.vec.Vec.deref code1
    let i2 ← 5#usize + p
    let i3 ← lift (UScalar.cast .U32 i2)
    let i4 ← lift (UScalar.cast .U32 verifier)
    let k ← oracle.item_mask a4 a1 a s2 i3 i4
    let a5 ← party.tags_plus t k
    let out1 ← nunatak.tags.encode a5 out
    ok (cont (iter1, out1))

/-- [nunatak_stateless::party::{nunatak_stateless::party::Run}::dealer_tags_for]: loop 1:
    Source: 'nunatak-stateless/src/party.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.party.Run.dealer_tags_for_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U8 64#usize)
  (v : alloc.vec.Vec (Array (alloc.vec.Vec Std.U32) 4#usize))
  (a1 : Array Std.U8 64#usize) (a2 : Array (Array Std.U8 32#usize) 4#usize)
  (prover : Std.Usize) (verifier : Std.Usize) (chi : nunatak.tags.Chi)
  (out : alloc.vec.Vec Std.U8) (i : Std.Usize) (code1 : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => party.Run.dealer_tags_for_loop0_loop0.body a v a1 a2
      prover verifier chi i code1 iter1 out1)
    (iter, out)

/-- [nunatak_stateless::party::{nunatak_stateless::party::Run}::dealer_tags_for]: loop body 0:
    Source: 'nunatak-stateless/src/party.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.party.Run.dealer_tags_for_loop0.body
  (v : alloc.vec.Vec (Std.U32 × Std.U32)) (a : Array Std.U8 64#usize)
  (v1 : alloc.vec.Vec (Array (alloc.vec.Vec Std.U32) 4#usize))
  (a1 : Array Std.U8 64#usize) (a2 : Array (Array Std.U8 32#usize) 4#usize)
  (prover : Std.Usize) (verifier : Std.Usize) (chi : nunatak.tags.Chi)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let (nu, a3) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.U32 ×
        Std.U32)) v i
    let code1 ← party.item_code nu (some a3)
    let out1 ←
      party.Run.dealer_tags_for_loop0_loop0
        { start := 0#usize, «end» := 6#usize } a v1 a1 a2 prover verifier chi
        out i code1
    ok (cont (iter1, out1))

/-- [nunatak_stateless::party::{nunatak_stateless::party::Run}::dealer_tags_for]: loop 0:
    Source: 'nunatak-stateless/src/party.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.party.Run.dealer_tags_for_loop0
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Std.U32 × Std.U32)) (a : Array Std.U8 64#usize)
  (v1 : alloc.vec.Vec (Array (alloc.vec.Vec Std.U32) 4#usize))
  (a1 : Array Std.U8 64#usize) (a2 : Array (Array Std.U8 32#usize) 4#usize)
  (prover : Std.Usize) (verifier : Std.Usize) (chi : nunatak.tags.Chi)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => party.Run.dealer_tags_for_loop0.body v a v1 a1 a2
      prover verifier chi iter1 out1)
    (iter, out)

/-- [nunatak_stateless::party::{nunatak_stateless::party::Run}::dealer_tags_for]: loop body 3:
    Source: 'nunatak-stateless/src/party.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.party.Run.dealer_tags_for_loop1_loop0.body
  (a : Array Std.U8 64#usize) (v : alloc.vec.Vec party.NonceHeld)
  (a1 : Array Std.U8 64#usize) (a2 : Array (Array Std.U8 32#usize) 4#usize)
  (prover : Std.Usize) (verifier : Std.Usize) (chi : nunatak.tags.Chi)
  (i : Std.Usize) (code1 : alloc.vec.Vec Std.U8)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some p =>
    let nh ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        party.NonceHeld) v i
    let v1 ← Array.index_usize nh.xi verifier
    let s := alloc.vec.Vec.deref v1
    let high ← party.poly s p
    let s1 := alloc.vec.Vec.deref high
    let t ← tags.poly_tag chi p s1
    let _ ←
      alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes) high
    let a3 ← Array.index_usize a2 prover
    let s2 := alloc.vec.Vec.deref code1
    let i1 ← lift (UScalar.cast .U32 p)
    let i2 ← lift (UScalar.cast .U32 verifier)
    let k ← oracle.item_mask a3 a1 a s2 i1 i2
    let a4 ← party.tags_plus t k
    let out1 ← nunatak.tags.encode a4 out
    ok (cont (iter1, out1))

/-- [nunatak_stateless::party::{nunatak_stateless::party::Run}::dealer_tags_for]: loop 3:
    Source: 'nunatak-stateless/src/party.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.party.Run.dealer_tags_for_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U8 64#usize)
  (v : alloc.vec.Vec party.NonceHeld) (a1 : Array Std.U8 64#usize)
  (a2 : Array (Array Std.U8 32#usize) 4#usize) (prover : Std.Usize)
  (verifier : Std.Usize) (chi : nunatak.tags.Chi) (out : alloc.vec.Vec Std.U8)
  (i : Std.Usize) (code1 : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => party.Run.dealer_tags_for_loop1_loop0.body a v a1 a2
      prover verifier chi i code1 iter1 out1)
    (iter, out)

/-- [nunatak_stateless::party::{nunatak_stateless::party::Run}::dealer_tags_for]: loop body 2:
    Source: 'nunatak-stateless/src/party.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.party.Run.dealer_tags_for_loop1.body
  (a : Array Std.U8 64#usize) (v : alloc.vec.Vec party.NonceHeld)
  (a1 : Array Std.U8 64#usize) (a2 : Array (Array Std.U8 32#usize) 4#usize)
  (prover : Std.Usize) (verifier : Std.Usize) (chi : nunatak.tags.Chi)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let nh ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        party.NonceHeld) v i
    let code1 ← party.item_code nh.nu none
    let out1 ←
      party.Run.dealer_tags_for_loop1_loop0
        { start := 0#usize, «end» := 5#usize } a v a1 a2 prover verifier chi
        out i code1
    ok (cont (iter1, out1))

/-- [nunatak_stateless::party::{nunatak_stateless::party::Run}::dealer_tags_for]: loop 2:
    Source: 'nunatak-stateless/src/party.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.party.Run.dealer_tags_for_loop1
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U8 64#usize)
  (v : alloc.vec.Vec party.NonceHeld) (a1 : Array Std.U8 64#usize)
  (a2 : Array (Array Std.U8 32#usize) 4#usize) (prover : Std.Usize)
  (verifier : Std.Usize) (chi : nunatak.tags.Chi) (out : alloc.vec.Vec Std.U8)
  :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => party.Run.dealer_tags_for_loop1.body a v a1 a2 prover
      verifier chi iter1 out1)
    (iter, out)

/-- [nunatak_stateless::party::{nunatak_stateless::party::Run}::dealer_tags_for]:
    Source: 'nunatak-stateless/src/party.rs' -/
def _root_.nunatak_stateless.party.Run.dealer_tags_for
  (self : party.Run) (keys1 : keys.Keys) (prover : Std.Usize)
  (verifier : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let a ← Array.index_usize keys1.seeds prover
  let (chi, key_masks) ← tags.lasting a keys1.kd keys1.rules verifier
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize
      9#usize (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes))
      key_masks
  let i := alloc.vec.Vec.len self.session.items
  let i1 ← 6#usize * i
  let i2 := alloc.vec.Vec.len self.nonces
  let i3 ← 5#usize * i2
  let i4 ← i1 + i3
  let i5 ← nunatak.tags.TAG_BYTES
  let i6 ← i5 * i4
  let out := alloc.vec.Vec.with_capacity Std.U8 i6
  let i7 := alloc.vec.Vec.len self.session.items
  let out1 ←
    party.Run.dealer_tags_for_loop0 { start := 0#usize, «end» := i7 }
      self.session.items self.mu self.xi2 keys1.kd keys1.seeds prover verifier
      chi out
  let i8 := alloc.vec.Vec.len self.nonces
  party.Run.dealer_tags_for_loop1 { start := 0#usize, «end» := i8 } self.mu
    self.nonces keys1.kd keys1.seeds prover verifier chi out1

/-- [nunatak_stateless::party::{nunatak_stateless::party::Run}::dealer_proof]:
    Source: 'nunatak-stateless/src/party.rs' -/
def _root_.nunatak_stateless.party.Run.dealer_proof
  (self : party.Run) (keys1 : keys.Keys) :
  Result ((core.result.Result ((alloc.vec.Vec Std.U8) × (alloc.vec.Vec Std.U8))
    Abort) × party.Run)
  := do
  let (_, a) ← adder.Adder.top self.adder self.view
  let e1 ← Array.index_usize self.parties 1#usize
  let e2 ← Array.index_usize self.parties 2#usize
  let pv ← party.dealer_prover_view self.view
  let a1 ← Array.index_usize a.rel adder.DEALER
  let r ← Array.index_usize a1 0#usize
  let a2 ← Array.index_usize a.rel adder.DEALER
  let r1 ← Array.index_usize a2 1#usize
  let a3 ← Array.index_usize keys1.seeds e2
  let a4 ← Array.index_usize keys1.seeds e1
  let r2 ← check.prove r r1 self.words a3 a4 self.dealer_salt pv
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r2
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i := alloc.vec.Vec.len self.session.items
    let i1 ← 6#usize * i
    let i2 := alloc.vec.Vec.len self.nonces
    let i3 ← 5#usize * i2
    let i4 ← i1 + i3
    let i5 ← nunatak.tags.TAG_BYTES
    let i6 ← i5 * i4
    let after ← link.MAC_BYTES + i6
    let v := val.coins
    let i7 := alloc.vec.Vec.len v
    let i8 ← i7 + after
    let to_first := alloc.vec.Vec.with_capacity Std.U8 i8
    let v1 := val.levels
    let i9 := alloc.vec.Vec.len v1
    let i10 ← i9 + after
    let to_second := alloc.vec.Vec.with_capacity Std.U8 i10
    let s := alloc.vec.Vec.deref v
    let to_first1 ←
      alloc.vec.Vec.extend_from_slice core.clone.CloneU8 to_first s
    let s1 := alloc.vec.Vec.deref v1
    let to_second1 ←
      alloc.vec.Vec.extend_from_slice core.clone.CloneU8 to_second s1
    let v2 ← adder.Adder.eta_of a 0#usize
    let eta1 ← party.plane_bytes v2 0#usize
    let v3 ← adder.Adder.eta_of a 1#usize
    let eta2 ← party.plane_bytes v3 0#usize
    let a5 ← Array.index_usize keys1.seeds e1
    let s2 := alloc.vec.Vec.deref eta1
    let a6 ← link.eta_mac a5 self.view s2
    let s3 ← lift (Array.to_slice a6)
    let to_first2 ←
      alloc.vec.Vec.extend_from_slice core.clone.CloneU8 to_first1 s3
    let a7 ← Array.index_usize keys1.seeds e2
    let s4 := alloc.vec.Vec.deref eta2
    let a8 ← link.eta_mac a7 self.view s4
    let s5 ← lift (Array.to_slice a8)
    let to_second2 ←
      alloc.vec.Vec.extend_from_slice core.clone.CloneU8 to_second1 s5
    let _ ←
      alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes) eta1
    let _ ←
      alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes) eta2
    let b ←
      link.Kind.Insts.CoreCmpPartialEqKind.eq self.session.kind
        link.Kind.Attempts
    if b
    then
      let t1 ←
        party.Run.dealer_tags_for
          { self with adder := a, top_view := self.view } keys1 e1 e2
      let t2 ←
        party.Run.dealer_tags_for
          { self with adder := a, top_view := self.view } keys1 e2 e1
      let s6 := alloc.vec.Vec.deref t1
      let to_first3 ←
        alloc.vec.Vec.extend_from_slice core.clone.CloneU8 to_first2 s6
      let s7 := alloc.vec.Vec.deref t2
      let to_second3 ←
        alloc.vec.Vec.extend_from_slice core.clone.CloneU8 to_second2 s7
      let _ ←
        alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes) t1
      let _ ←
        alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes) t2
      ok (core.result.Result.Ok (to_first3, to_second3),
        { self with adder := a, top_view := self.view })
    else
      ok (core.result.Result.Ok (to_first2, to_second2),
        { self with adder := a, top_view := self.view })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r3 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        ((alloc.vec.Vec Std.U8) × (alloc.vec.Vec Std.U8))
        (core.convert.FromSame Abort) residual
    ok (r3, { self with adder := a, top_view := self.view })

/-- [nunatak_stateless::party::{nunatak_stateless::party::Run}::dealer_round]:
    Source: 'nunatak-stateless/src/party.rs' -/
def _root_.nunatak_stateless.party.Run.dealer_round
  (self : party.Run) (keys1 : keys.Keys)
  (plain : Array (alloc.vec.Vec Std.U8) 3#usize) :
  Result ((core.result.Result ((Array (alloc.vec.Vec Std.U8) 3#usize) × (Array
    Bool 3#usize)) Abort) × party.Run)
  := do
  let due := Array.repeat 3#usize false
  let a ←
    if self.round >= 1#usize
    then
      if self.round <= self.exchanges
      then
        do
        let s ← lift (Array.to_slice (Std.Array.empty Std.U64))
        let (_, a1) ← adder.Adder.hear self.adder self.round s
        ok a1
      else ok self.adder
    else ok self.adder
  if self.round < self.exchanges
  then
    let i ← self.round + 1#usize
    let (_, a1) ← adder.Adder.open a i self.view
    let i1 ← self.round + 1#usize
    let a2 ← adder.Adder.deal_products a1 i1
    let (v, a3) ← adder.Adder.dealt a2
    let v1 ← party.plane_bytes v 0#usize
    massert (2#usize < 3#usize)
    let (v2, index_mut_back) ←
      Array.index_mut_usize
        (Array.make 3#usize [
          alloc.vec.Vec.new Std.U8, alloc.vec.Vec.new Std.U8, alloc.vec.Vec.new
          Std.U8
          ]) 2#usize
    let out := index_mut_back v2
    let out1 ← Array.update out 2#usize v1
    let due1 ← Array.update due 2#usize true
    ok (core.result.Result.Ok (out1, due1), { self with adder := a3 })
  else
    if self.round = self.exchanges
    then
      let (r, self1) ← party.Run.dealer_proof { self with adder := a } keys1
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let (to_first, to_second) := val
        massert (1#usize < 3#usize)
        let (v, index_mut_back) ←
          Array.index_mut_usize
            (Array.make 3#usize [
              alloc.vec.Vec.new Std.U8, alloc.vec.Vec.new Std.U8,
              alloc.vec.Vec.new Std.U8
              ]) 1#usize
        let out := index_mut_back v
        let out1 ← Array.update out 1#usize to_first
        massert (2#usize < 3#usize)
        let (v1, index_mut_back1) ← Array.index_mut_usize out1 2#usize
        let out2 := index_mut_back1 v1
        let out3 ← Array.update out2 2#usize to_second
        ok (core.result.Result.Ok (out3,
          Array.make 3#usize [ false, true, true ]), self1)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r1 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            ((Array (alloc.vec.Vec Std.U8) 3#usize) × (Array Bool 3#usize))
            (core.convert.FromSame Abort) residual
        ok (r1, self1)
    else
      let i ← self.exchanges + 1#usize
      if self.round = i
      then
        let e1 ← Array.index_usize self.parties 1#usize
        let e2 ← Array.index_usize self.parties 2#usize
        let v ← Array.index_usize plain 1#usize
        let s := alloc.vec.Vec.deref v
        let r ←
          party.Run.dealer_verdict { self with adder := a } keys1 s adder.FIRST
            e1 e2
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf with
        | core.ops.control_flow.ControlFlow.Continue val =>
          let v1 ← Array.index_usize plain 2#usize
          let s1 := alloc.vec.Vec.deref v1
          let r1 ←
            party.Run.dealer_verdict { self with adder := a } keys1 s1
              adder.SECOND e2 e1
          let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
          match cf1 with
          | core.ops.control_flow.ControlFlow.Continue val1 =>
            massert (1#usize < 3#usize)
            let (v2, index_mut_back) ←
              Array.index_mut_usize
                (Array.make 3#usize [
                  alloc.vec.Vec.new Std.U8, alloc.vec.Vec.new Std.U8,
                  alloc.vec.Vec.new Std.U8
                  ]) 1#usize
            let out := index_mut_back v2
            let out1 ← Array.update out 1#usize val1
            let v3 ← alloc.vec.CloneVec.clone core.clone.CloneU8 val
            massert (2#usize < 3#usize)
            let (v4, index_mut_back1) ← Array.index_mut_usize out1 2#usize
            let out2 := index_mut_back1 v4
            let out3 ← Array.update out2 2#usize v3
            ok (core.result.Result.Ok (out3,
              Array.make 3#usize [ false, true, true ]),
              { self with adder := a, done := true })
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r2 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                ((Array (alloc.vec.Vec Std.U8) 3#usize) × (Array Bool 3#usize))
                (core.convert.FromSame Abort) residual
            ok (r2, { self with adder := a })
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r1 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              ((Array (alloc.vec.Vec Std.U8) 3#usize) × (Array Bool 3#usize))
              (core.convert.FromSame Abort) residual
          ok (r1, { self with adder := a })
      else ok (core.result.Result.Err Abort.Order, { self with adder := a })

/-- [nunatak_stateless::party::{nunatak_stateless::party::Run}::reported]: loop body 1:
    Source: 'nunatak-stateless/src/party.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.party.Run.reported_loop0_loop0.body
  (i : Std.Usize) (a : Array Std.U8 64#usize) (keys1 : keys.Keys)
  (fact : link.Fact) (iter : core.ops.range.Range Std.Usize)
  (directed : Array (Array Std.U8 32#usize) 4#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U8
    32#usize) 4#usize)) (keys.Keys × (Array (Array Std.U8 32#usize) 4#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (keys1, directed))
  | some x =>
    if x != i
    then
      let b ← Array.index_usize keys1.lacks x
      if b
      then ok (cont (iter1, directed))
      else
        let a1 ← Array.index_usize keys1.pair x
        let a2 ← link.directed a1 keys1.kd a i x fact
        let a3 ← Array.update directed x a2
        ok (cont (iter1, a3))
    else ok (cont (iter1, directed))

/-- [nunatak_stateless::party::{nunatak_stateless::party::Run}::reported]: loop 1:
    Source: 'nunatak-stateless/src/party.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.party.Run.reported_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (a : Array Std.U8 64#usize) (keys1 : keys.Keys) (fact : link.Fact)
  (directed : Array (Array Std.U8 32#usize) 4#usize) :
  Result (keys.Keys × (Array (Array Std.U8 32#usize) 4#usize))
  := do
  loop
    (fun (iter1, directed1) => party.Run.reported_loop0_loop0.body i a keys1
      fact iter1 directed1)
    (iter, directed)

/-- [nunatak_stateless::party::{nunatak_stateless::party::Run}::reported]: loop body 0:
    Source: 'nunatak-stateless/src/party.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.party.Run.reported_loop0.body
  (i : Std.Usize) (a : Array Std.U8 64#usize) (v : alloc.vec.Vec link.Fact)
  (iter : core.ops.range.Range Std.Usize) (keys1 : keys.Keys)
  (out : alloc.vec.Vec link.Reported) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × keys.Keys ×
    (alloc.vec.Vec link.Reported)) (alloc.vec.Vec link.Reported))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i1 =>
    let fact ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice link.Fact) v
        i1
    let a1 := Array.repeat 32#usize 0#u8
    let directed := Array.repeat 4#usize a1
    let (keys2, directed1) ←
      party.Run.reported_loop0_loop0
        { start := 0#usize, «end» := params.PARTIES } i a keys1 fact directed
    let cookie ← link.cookie keys2.cookie keys2.kd a fact
    let f ← link.Fact.Insts.CoreCloneClone.clone fact
    let out1 ←
      alloc.vec.Vec.push out ({ fact := f, cookie, directed := directed1 } :
        link.Reported)
    ok (cont (iter1, keys2, out1))

/-- [nunatak_stateless::party::{nunatak_stateless::party::Run}::reported]: loop 0:
    Source: 'nunatak-stateless/src/party.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.party.Run.reported_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (a : Array Std.U8 64#usize) (v : alloc.vec.Vec link.Fact) (keys1 : keys.Keys)
  (out : alloc.vec.Vec link.Reported) :
  Result (alloc.vec.Vec link.Reported)
  := do
  loop
    (fun (iter1, keys2, out1) => party.Run.reported_loop0.body i a v iter1
      keys2 out1)
    (iter, keys1, out)

/-- [nunatak_stateless::party::{nunatak_stateless::party::Run}::reported]:
    Source: 'nunatak-stateless/src/party.rs' -/
def _root_.nunatak_stateless.party.Run.reported
  (self : party.Run) (keys1 : keys.Keys) :
  Result (alloc.vec.Vec link.Reported)
  := do
  let i := alloc.vec.Vec.len self.report
  let out := alloc.vec.Vec.with_capacity link.Reported i
  let i1 := alloc.vec.Vec.len self.report
  party.Run.reported_loop0 { start := self.reported_until, «end» := i1 }
    self.me self.mu self.report keys1 out

/-- [nunatak_stateless::party::slot_names]:
    Source: 'nunatak-stateless/src/party.rs' -/
def _root_.nunatak_stateless.party.slot_names
  (kd : Array Std.U8 64#usize) (message : Option (alloc.vec.Vec Std.U8))
  (slot : Option (Array Std.U8 64#usize)) :
  Result Bool
  := do
  match message with
  | none => ok (core.option.Option.is_none slot)
  | some m =>
    let s := alloc.vec.Vec.deref m
    let a ← link.slot_hash kd s
    core.option.Option.Insts.CoreCmpPartialEqOption.eq
      (Array.Insts.CoreCmpPartialEqArray 64#usize core.cmp.PartialEqU8) slot
      (some a)

/-- [nunatak_stateless::party::{nunatak_stateless::party::Run}::open_from]:
    Source: 'nunatak-stateless/src/party.rs' -/
def _root_.nunatak_stateless.party.Run.open_from
  (self : party.Run) (keys1 : keys.Keys) (d : link.Delivery) (l : Std.Usize)
  (due : Bool) (plain : Array (alloc.vec.Vec Std.U8) 3#usize) :
  Result ((core.result.Result Unit Abort) × (Array (alloc.vec.Vec Std.U8)
    3#usize))
  := do
  let me ← party.place self.role
  let o ← Array.index_usize self.sent l
  let i ← link.slot_place me l
  let o1 ← Array.index_usize d.slots i
  let b ← party.slot_names keys1.kd o o1
  if b
  then
    let o2 ← Array.index_usize d.inbox l
    let i1 ← link.slot_place l me
    let o3 ← Array.index_usize d.slots i1
    let b1 ← party.slot_names keys1.kd o2 o3
    if b1
    then
      let o4 ← Array.index_usize d.inbox l
      match o4 with
      | none =>
        if due
        then ok (core.result.Result.Err Abort.Link, plain)
        else ok (core.result.Result.Ok (), plain)
      | some m =>
        if due
        then
          let «from» ← Array.index_usize self.parties l
          let a ← Array.index_usize keys1.pair «from»
          let a1 ← Array.index_usize keys1.names «from»
          let s := alloc.vec.Vec.deref m
          let r ← link.decrypt_named a a1 self.view «from» self.me s
          let cf ← core.result.Result.Insts.CoreOpsTry.branch r
          match cf with
          | core.ops.control_flow.ControlFlow.Continue val =>
            massert (l < 3#usize)
            let (v, index_mut_back) ← Array.index_mut_usize plain l
            let plain1 := index_mut_back v
            let plain2 ← Array.update plain1 l val
            ok (core.result.Result.Ok (), plain2)
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r1 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                Unit (core.convert.FromSame Abort) residual
            ok (r1, plain)
        else ok (core.result.Result.Err Abort.Link, plain)
    else ok (core.result.Result.Err Abort.Link, plain)
  else ok (core.result.Result.Err Abort.Link, plain)

/-- [nunatak_stateless::party::{nunatak_stateless::party::Run}::due_from]:
    Source: 'nunatak-stateless/src/party.rs' -/
def _root_.nunatak_stateless.party.Run.due_from (self : party.Run) : Result (Array Bool 3#usize) := do
  let attempts ←
    link.Kind.Insts.CoreCmpPartialEqKind.eq self.session.kind
      link.Kind.Attempts
  match self.role with
  | adder.Role.Dealer =>
    let i ← self.exchanges + 1#usize
    let i1 ← self.exchanges + 1#usize
    ok (Array.make 3#usize [ false, self.round = i, self.round = i1 ])
  | adder.Role.First =>
    let i ← self.exchanges + 1#usize
    let from_d : Bool ←
      if self.round = i
      then ok true
      else do
           let i1 ← self.exchanges + 2#usize
           ok (self.round = i1)
    if self.round >= 1#usize
    then
      let i1 ← self.exchanges + 3#usize
      if self.round <= i1
      then ok (Array.make 3#usize [ from_d, false, true ])
      else
        if attempts
        then
          let i2 ← self.exchanges + 4#usize
          if self.round = i2
          then ok (Array.make 3#usize [ from_d, false, true ])
          else
            let i3 ← self.exchanges + 6#usize
            ok (Array.make 3#usize [ from_d, false, self.round = i3 ])
        else ok (Array.make 3#usize [ from_d, false, false ])
    else
      if attempts
      then
        let i1 ← self.exchanges + 4#usize
        if self.round = i1
        then ok (Array.make 3#usize [ from_d, false, true ])
        else
          let i2 ← self.exchanges + 6#usize
          ok (Array.make 3#usize [ from_d, false, self.round = i2 ])
      else ok (Array.make 3#usize [ from_d, false, false ])
  | adder.Role.Second =>
    let from_d : Bool ←
      if self.round <= self.exchanges
      then ok true
      else
        do
        let i ← self.exchanges + 1#usize
        if self.round = i
        then ok true
        else let i1 ← self.exchanges + 2#usize
             ok (self.round = i1)
    if self.round >= 1#usize
    then
      let i ← self.exchanges + 3#usize
      if self.round <= i
      then ok (Array.make 3#usize [ from_d, true, false ])
      else
        if attempts
        then
          let i1 ← self.exchanges + 5#usize
          ok (Array.make 3#usize [ from_d, self.round = i1, false ])
        else ok (Array.make 3#usize [ from_d, false, false ])
    else
      if attempts
      then
        let i ← self.exchanges + 5#usize
        ok (Array.make 3#usize [ from_d, self.round = i, false ])
      else ok (Array.make 3#usize [ from_d, false, false ])

/-- [nunatak_stateless::party::{nunatak_stateless::party::Run}::open_delivery]: loop body 0:
    Source: 'nunatak-stateless/src/party.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.party.Run.open_delivery_loop.body
  (s : link.Session) (r : adder.Role) (i : Std.Usize)
  (a : Array Std.Usize 3#usize) (a1 : Array Std.U8 64#usize)
  (a2 : Array Std.U8 64#usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (i3 : Std.Usize) (a3 : adder.Adder)
  (a4 : Array (Option (alloc.vec.Vec Std.U8)) 3#usize) (b : Bool)
  (v : alloc.vec.Vec party.NonceHeld)
  (v1 : alloc.vec.Vec (Array (alloc.vec.Vec Std.U32) 4#usize))
  (a5 : Array Std.U8 64#usize) (a6 : Array Std.U8 32#usize)
  (a7 : Array Std.U8 32#usize)
  (p : (nunatak.field.Gf256 × nunatak.field.Gf256)) (b1 : wiped.Bytes)
  (a8 : Array Std.U8 64#usize)
  (p1 : (nunatak.field.Gf256 × nunatak.field.Gf256)) (b2 : wiped.Bytes)
  (a9 : Array Std.U8 32#usize) (v2 : alloc.vec.Vec (Array Std.U32 9#usize))
  (v3 : alloc.vec.Vec party.Attempt) (v4 : alloc.vec.Vec (Option Std.Usize))
  (v5 : alloc.vec.Vec link.Fact) (i4 : Std.Usize)
  (o : Option (alloc.vec.Vec Std.U8)) (keys1 : keys.Keys)
  (a10 : Array (Option (alloc.vec.Vec Std.U8)) 3#usize)
  (a11 : Array (Option (Array Std.U8 64#usize)) 6#usize) (me : Std.Usize)
  (due : Array Bool 3#usize) (iter : core.ops.range.Range Std.Usize)
  (plain : Array (alloc.vec.Vec Std.U8) 3#usize) (ok1 : Bool) (why : Abort) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (alloc.vec.Vec
    Std.U8) 3#usize) × Bool × Abort) ((Array (alloc.vec.Vec Std.U8) 3#usize) ×
    Bool × Abort))
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none => ok (done (plain, ok1, why))
  | some l =>
    if ok1
    then
      if l != me
      then
        let b3 ← Array.index_usize due l
        let (step, plain1) ←
          party.Run.open_from
            {
              session := s,
              role := r,
              me := i,
              parties := a,
              mu := a1,
              view := a2,
              round := i1,
              exchanges := i2,
              words := i3,
              adder := a3,
              sent := a4,
              done := b,
              nonces := v,
              xi2 := v1,
              top_view := a5,
              salt := a6,
              dealer_salt := a7,
              other_pair := p,
              other_coins := b1,
              other_view := a8,
              dealer_pair := p1,
              dealer_coins := b2,
              eta_mac := a9,
              dealer_tags := v2,
              attempts := v3,
              passes := v4,
              report := v5,
              reported_until := i4,
              signature := o
            } keys1 { inbox := a10, slots := a11 } l b3 plain
        match step with
        | core.result.Result.Ok _ => ok (cont (iter1, plain1, true, why))
        | core.result.Result.Err e => ok (cont (iter1, plain1, false, e))
      else ok (cont (iter1, plain, true, why))
    else ok (cont (iter1, plain, false, why))

/-- [nunatak_stateless::party::{nunatak_stateless::party::Run}::open_delivery]: loop 0:
    Source: 'nunatak-stateless/src/party.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.party.Run.open_delivery_loop
  (iter : core.ops.range.Range Std.Usize) (s : link.Session) (r : adder.Role)
  (i : Std.Usize) (a : Array Std.Usize 3#usize) (a1 : Array Std.U8 64#usize)
  (a2 : Array Std.U8 64#usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (i3 : Std.Usize) (a3 : adder.Adder)
  (a4 : Array (Option (alloc.vec.Vec Std.U8)) 3#usize) (b : Bool)
  (v : alloc.vec.Vec party.NonceHeld)
  (v1 : alloc.vec.Vec (Array (alloc.vec.Vec Std.U32) 4#usize))
  (a5 : Array Std.U8 64#usize) (a6 : Array Std.U8 32#usize)
  (a7 : Array Std.U8 32#usize)
  (p : (nunatak.field.Gf256 × nunatak.field.Gf256)) (b1 : wiped.Bytes)
  (a8 : Array Std.U8 64#usize)
  (p1 : (nunatak.field.Gf256 × nunatak.field.Gf256)) (b2 : wiped.Bytes)
  (a9 : Array Std.U8 32#usize) (v2 : alloc.vec.Vec (Array Std.U32 9#usize))
  (v3 : alloc.vec.Vec party.Attempt) (v4 : alloc.vec.Vec (Option Std.Usize))
  (v5 : alloc.vec.Vec link.Fact) (i4 : Std.Usize)
  (o : Option (alloc.vec.Vec Std.U8)) (keys1 : keys.Keys)
  (a10 : Array (Option (alloc.vec.Vec Std.U8)) 3#usize)
  (a11 : Array (Option (Array Std.U8 64#usize)) 6#usize) (me : Std.Usize)
  (due : Array Bool 3#usize) (plain : Array (alloc.vec.Vec Std.U8) 3#usize)
  (ok1 : Bool) (why : Abort) :
  Result ((Array (alloc.vec.Vec Std.U8) 3#usize) × Bool × Abort)
  := do
  loop
    (fun (iter1, plain1, ok2, why1) => party.Run.open_delivery_loop.body s r i
      a a1 a2 i1 i2 i3 a3 a4 b v v1 a5 a6 a7 p b1 a8 p1 b2 a9 v2 v3 v4 v5 i4 o
      keys1 a10 a11 me due iter1 plain1 ok2 why1)
    (iter, plain, ok1, why)

/-- [nunatak_stateless::party::{nunatak_stateless::party::Run}::open_delivery]:
    Source: 'nunatak-stateless/src/party.rs' -/
def _root_.nunatak_stateless.party.Run.open_delivery
  (self : party.Run) (keys1 : keys.Keys) (d : link.Delivery) :
  Result (core.result.Result (Array (alloc.vec.Vec Std.U8) 3#usize) Abort)
  := do
  let me ← party.place self.role
  let due ← party.Run.due_from self
  let o ← Array.index_usize d.inbox me
  let b := core.option.Option.is_some o
  if b
  then ok (core.result.Result.Err Abort.Link)
  else
    let (plain, ok1, why) ←
      party.Run.open_delivery_loop { start := 0#usize, «end» := 3#usize }
        self.session self.role self.me self.parties self.mu self.view
        self.round self.exchanges self.words self.adder self.sent self.done
        self.nonces self.xi2 self.top_view self.salt self.dealer_salt
        self.other_pair self.other_coins self.other_view self.dealer_pair
        self.dealer_coins self.eta_mac self.dealer_tags self.attempts
        self.passes self.report self.reported_until self.signature keys1
        d.inbox d.slots me due
        (Array.make 3#usize [
          alloc.vec.Vec.new Std.U8, alloc.vec.Vec.new Std.U8, alloc.vec.Vec.new
          Std.U8
          ]) true Abort.Link
    if ok1
    then ok (core.result.Result.Ok plain)
    else
      let _ ←
        Array.Insts.ZeroizeZeroize.zeroize (alloc.vec.Vec.Insts.ZeroizeZeroize
          (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) plain
      ok (core.result.Result.Err why)

/-- [nunatak_stateless::party::{nunatak_stateless::party::Run}::encrypt_reply]: loop body 0:
    Source: 'nunatak-stateless/src/party.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.party.Run.encrypt_reply_loop.body
  (i : Std.Usize) (a : Array Std.Usize 3#usize) (a1 : Array Std.U8 64#usize)
  (keys1 : keys.Keys) (out : Array (alloc.vec.Vec Std.U8) 3#usize)
  (due : Array Bool 3#usize) (iter : core.ops.range.Range Std.Usize)
  (a2 : Array (Option (alloc.vec.Vec Std.U8)) 3#usize) (reply : link.Reply) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Option
    (alloc.vec.Vec Std.U8)) 3#usize) × link.Reply) ((Array (Option
    (alloc.vec.Vec Std.U8)) 3#usize) × link.Reply))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (a2, reply))
  | some l =>
    let b ← Array.index_usize due l
    if b
    then
      let «to» ← Array.index_usize a l
      let a3 ← Array.index_usize keys1.pair «to»
      let a4 ← Array.index_usize keys1.names «to»
      let v ← Array.index_usize out l
      let s := alloc.vec.Vec.deref v
      let encrypted ← link.encrypt_named a3 a4 a1 i «to» s
      let v1 ← alloc.vec.CloneVec.clone core.clone.CloneU8 encrypted
      massert (l < 3#usize)
      let (o1, index_mut_back) ← Array.index_mut_usize a2 l
      let a5 := index_mut_back o1
      let a6 ← Array.update a5 l (some v1)
      massert (l < 3#usize)
      let (o2, index_mut_back1) ← Array.index_mut_usize reply.out l
      let a7 := index_mut_back1 o2
      let a8 ← Array.update a7 l (some encrypted)
      ok (cont (iter1, a6, { reply with out := a8 }))
    else ok (cont (iter1, a2, reply))

/-- [nunatak_stateless::party::{nunatak_stateless::party::Run}::encrypt_reply]: loop 0:
    Source: 'nunatak-stateless/src/party.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.party.Run.encrypt_reply_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (a : Array Std.Usize 3#usize) (a1 : Array Std.U8 64#usize)
  (a2 : Array (Option (alloc.vec.Vec Std.U8)) 3#usize) (keys1 : keys.Keys)
  (out : Array (alloc.vec.Vec Std.U8) 3#usize) (due : Array Bool 3#usize)
  (reply : link.Reply) :
  Result ((Array (Option (alloc.vec.Vec Std.U8)) 3#usize) × link.Reply)
  := do
  loop
    (fun (iter1, a3, reply1) => party.Run.encrypt_reply_loop.body i a a1 keys1
      out due iter1 a3 reply1)
    (iter, a2, reply)

/-- [nunatak_stateless::party::{nunatak_stateless::party::Run}::encrypt_reply]:
    Source: 'nunatak-stateless/src/party.rs' -/
def _root_.nunatak_stateless.party.Run.encrypt_reply
  (self : party.Run) (keys1 : keys.Keys)
  (out : Array (alloc.vec.Vec Std.U8) 3#usize) (due : Array Bool 3#usize) :
  Result (link.Reply × party.Run)
  := do
  let reply ← link.Reply.Insts.CoreDefaultDefault.default
  let (a, reply1) ←
    party.Run.encrypt_reply_loop { start := 0#usize, «end» := 3#usize } 
      self.me self.parties self.view (Array.make 3#usize [ none, none, none ])
      keys1 out due reply
  let _ ←
    Array.Insts.ZeroizeZeroize.zeroize (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) out
  ok (reply1, { self with sent := a })

/-- [nunatak_stateless::party::{nunatak_stateless::party::Run}::step]:
    Source: 'nunatak-stateless/src/party.rs' -/
def _root_.nunatak_stateless.party.Run.step
  (self : party.Run) (keys1 : keys.Keys) (d : link.Delivery) :
  Result ((core.result.Result link.Reply Abort) × party.Run)
  := do
  if self.done
  then ok (core.result.Result.Err Abort.Order, self)
  else
    let r ← party.Run.open_delivery self keys1 d
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let a ← link.next_view self.view d.slots
      let (self1, made) ←
        match self.role with
        | adder.Role.Dealer =>
          do
          let (made1, self2) ←
            party.Run.dealer_round { self with view := a } keys1 val
          ok (self2, made1)
        | adder.Role.First =>
          do
          let (made1, self2) ←
            party.Run.evaluator_round { self with view := a } keys1 val
              self.view
          ok (self2, made1)
        | adder.Role.Second =>
          do
          let (made1, self2) ←
            party.Run.evaluator_round { self with view := a } keys1 val
              self.view
          ok (self2, made1)
      let _ ←
        Array.Insts.ZeroizeZeroize.zeroize (alloc.vec.Vec.Insts.ZeroizeZeroize
          (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) val
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch made
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let (out, due) := val1
        let i ← self1.round + 1#usize
        let (reply, self2) ←
          party.Run.encrypt_reply { self1 with round := i } keys1 out due
        let v ← party.Run.reported self2 keys1
        let i1 := alloc.vec.Vec.len self2.report
        if self2.done
        then
          let (o, o1) := core.option.Option.take self2.signature
          ok (core.result.Result.Ok
            { reply with report := v, signature := o, done := true },
            { self2 with reported_until := i1, signature := o1 })
        else
          ok (core.result.Result.Ok { reply with report := v },
            { self2 with reported_until := i1 })
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r1 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            link.Reply (core.convert.FromSame Abort) residual
        ok (r1, self1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          link.Reply (core.convert.FromSame Abort) residual
      ok (r1, self)

/-- [nunatak_stateless::party::{impl core::ops::drop::Drop for nunatak_stateless::party::NonceHeld}::drop]: loop body 0:
    Source: 'nunatak-stateless/src/party.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.party.NonceHeld.Insts.CoreOpsDropDrop.drop_loop.body
  (iter : core.ops.range.Range Std.Usize) (self : party.NonceHeld) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × party.NonceHeld)
    party.NonceHeld)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some j =>
    let (v, index_mut_back) ← Array.index_mut_usize self.y j
    let v1 ←
      alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes) v
    let (v2, index_mut_back1) ← Array.index_mut_usize self.xi j
    let v3 ←
      alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes) v2
    let (v4, index_mut_back2) ← Array.index_mut_usize self.dither j
    let v5 ←
      alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes) v4
    let a := index_mut_back2 v5
    let a1 := index_mut_back1 v3
    let a2 := index_mut_back v1
    ok (cont (iter1, { self with y := a2, xi := a1, dither := a }))

/-- [nunatak_stateless::party::{impl core::ops::drop::Drop for nunatak_stateless::party::NonceHeld}::drop]: loop 0:
    Source: 'nunatak-stateless/src/party.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.party.NonceHeld.Insts.CoreOpsDropDrop.drop_loop
  (iter : core.ops.range.Range Std.Usize) (self : party.NonceHeld) :
  Result party.NonceHeld
  := do
  loop
    (fun (iter1, self1) => party.NonceHeld.Insts.CoreOpsDropDrop.drop_loop.body
      iter1 self1)
    (iter, self)

/-- [nunatak_stateless::party::{impl core::ops::drop::Drop for nunatak_stateless::party::NonceHeld}::drop]:
    Source: 'nunatak-stateless/src/party.rs' -/
@[reducible]
def _root_.nunatak_stateless.party.NonceHeld.Insts.CoreOpsDropDrop.drop
  (self : party.NonceHeld) : Result party.NonceHeld := do
  party.NonceHeld.Insts.CoreOpsDropDrop.drop_loop
    { start := 0#usize, «end» := params.PARTIES } self

/-- [nunatak_stateless::party::hold_nonce]: loop body 0:
    Source: 'nunatak-stateless/src/party.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.party.hold_nonce_loop.body
  (keys1 : keys.Keys) (mu : Array Std.U8 64#usize) (nu : Std.U32)
  (iter : core.ops.range.Range Std.Usize)
  (a : Array (alloc.vec.Vec Std.U32) 4#usize)
  (a1 : Array (alloc.vec.Vec Std.U32) 4#usize)
  (a2 : Array (alloc.vec.Vec Std.U8) 4#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (alloc.vec.Vec
    Std.U32) 4#usize) × (Array (alloc.vec.Vec Std.U32) 4#usize) × (Array
    (alloc.vec.Vec Std.U8) 4#usize)) ((Array (alloc.vec.Vec Std.U32) 4#usize) ×
    (Array (alloc.vec.Vec Std.U32) 4#usize) × (Array (alloc.vec.Vec Std.U8)
    4#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (a, a1, a2))
  | some j =>
    if j != keys1.me
    then
      let a3 ← Array.index_usize keys1.seeds j
      let n ← pieces.Nonce.expand a3 keys1.kd mu nu
      let v ← pieces.Nonce.xi n
      massert (j < 4#usize)
      let (v1, index_mut_back) ← Array.index_mut_usize a1 j
      let a4 := index_mut_back v1
      let a5 ← Array.update a4 j v
      let v2 ← alloc.vec.CloneVec.clone core.clone.CloneU32 n.y
      massert (j < 4#usize)
      let (v3, index_mut_back1) ← Array.index_mut_usize a j
      let a6 := index_mut_back1 v3
      let a7 ← Array.update a6 j v2
      let v4 ← alloc.vec.CloneVec.clone core.clone.CloneU8 n.dither
      massert (j < 4#usize)
      let (v5, index_mut_back2) ← Array.index_mut_usize a2 j
      let a8 := index_mut_back2 v5
      let a9 ← Array.update a8 j v4
      ok (cont (iter1, a7, a5, a9))
    else ok (cont (iter1, a, a1, a2))

/-- [nunatak_stateless::party::hold_nonce]: loop 0:
    Source: 'nunatak-stateless/src/party.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.party.hold_nonce_loop
  (iter : core.ops.range.Range Std.Usize) (keys1 : keys.Keys)
  (mu : Array Std.U8 64#usize) (nu : Std.U32)
  (a : Array (alloc.vec.Vec Std.U32) 4#usize)
  (a1 : Array (alloc.vec.Vec Std.U32) 4#usize)
  (a2 : Array (alloc.vec.Vec Std.U8) 4#usize) :
  Result ((Array (alloc.vec.Vec Std.U32) 4#usize) × (Array (alloc.vec.Vec
    Std.U32) 4#usize) × (Array (alloc.vec.Vec Std.U8) 4#usize))
  := do
  loop
    (fun (iter1, a3, a4, a5) => party.hold_nonce_loop.body keys1 mu nu iter1 a3
      a4 a5)
    (iter, a, a1, a2)

/-- [nunatak_stateless::party::hold_nonce]:
    Source: 'nunatak-stateless/src/party.rs' -/
def _root_.nunatak_stateless.party.hold_nonce
  (keys1 : keys.Keys) (mu : Array Std.U8 64#usize) (nu : Std.U32)
  (g : alloc.vec.Vec Std.U8) :
  Result party.NonceHeld
  := do
  let a ←
    core.default.DefaultArray.default 4#usize
      (alloc.vec.Vec.Insts.CoreDefaultDefault Std.U32)
  let a1 ←
    core.default.DefaultArray.default 4#usize
      (alloc.vec.Vec.Insts.CoreDefaultDefault Std.U32)
  let a2 ←
    core.default.DefaultArray.default 4#usize
      (alloc.vec.Vec.Insts.CoreDefaultDefault Std.U8)
  let (a3, a4, a5) ←
    party.hold_nonce_loop { start := 0#usize, «end» := params.PARTIES } keys1
      mu nu a a1 a2
  ok { nu, g, y := a3, xi := a4, dither := a5 }

/-- [nunatak_stateless::party::holds]:
    Source: 'nunatak-stateless/src/party.rs' -/
def _root_.nunatak_stateless.party.holds
  (keys1 : keys.Keys) (mu : Array Std.U8 64#usize)
  (others : Array Std.Usize 2#usize) (g : link.Given) :
  Result Bool
  := do
  match g.proof with
  | link.Proof.Cookie c =>
    let s ← lift (Array.to_slice c)
    let a ← link.cookie keys1.cookie keys1.kd mu g.fact
    let s1 ← lift (Array.to_slice a)
    code.same s s1
  | link.Proof.Pair a b =>
    let i ← Array.index_usize others 0#usize
    let a1 ← Array.index_usize keys1.pair i
    let i1 ← Array.index_usize others 0#usize
    let x ← link.directed a1 keys1.kd mu i1 keys1.me g.fact
    let i2 ← Array.index_usize others 1#usize
    let a2 ← Array.index_usize keys1.pair i2
    let i3 ← Array.index_usize others 1#usize
    let y ← link.directed a2 keys1.kd mu i3 keys1.me g.fact
    let s ← lift (Array.to_slice a)
    let s1 ← lift (Array.to_slice x)
    let first ← code.same s s1
    let s2 ← lift (Array.to_slice b)
    let s3 ← lift (Array.to_slice y)
    let second ← code.same s2 s3
    if first
    then ok second
    else ok false

/-- [nunatak_stateless::party::has_fact]: loop body 0:
    Source: 'nunatak-stateless/src/party.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.party.has_fact_loop.body
  (keys1 : keys.Keys) (mu : Array Std.U8 64#usize)
  (others : Array Std.Usize 2#usize) (given : Slice link.Given)
  (fact : link.Fact) (iter : core.ops.range.Range Std.Usize) (ok1 : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done ok1)
  | some j =>
    if ok1
    then ok (cont (iter1, true))
    else
      let g ← Slice.index_usize given j
      let b ← link.Fact.Insts.CoreCmpPartialEqFact.eq g.fact fact
      if b
      then
        let g1 ← Slice.index_usize given j
        let ok2 ← party.holds keys1 mu others g1
        ok (cont (iter1, ok2))
      else ok (cont (iter1, false))

/-- [nunatak_stateless::party::has_fact]: loop 0:
    Source: 'nunatak-stateless/src/party.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.party.has_fact_loop
  (iter : core.ops.range.Range Std.Usize) (keys1 : keys.Keys)
  (mu : Array Std.U8 64#usize) (others : Array Std.Usize 2#usize)
  (given : Slice link.Given) (fact : link.Fact) (ok1 : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, ok2) => party.has_fact_loop.body keys1 mu others given fact
      iter1 ok2)
    (iter, ok1)

/-- [nunatak_stateless::party::has_fact]:
    Source: 'nunatak-stateless/src/party.rs' -/
def _root_.nunatak_stateless.party.has_fact
  (keys1 : keys.Keys) (mu : Array Std.U8 64#usize)
  (others : Array Std.Usize 2#usize) (given : Slice link.Given)
  (fact : link.Fact) :
  Result Bool
  := do
  let i := Slice.len given
  party.has_fact_loop { start := 0#usize, «end» := i } keys1 mu others given
    fact false

/-- [nunatak_stateless::party::lists]: loop body 0:
    Source: 'nunatak-stateless/src/party.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.party.lists_loop.body
  (listed : Slice Std.U32) (nu : Std.U32)
  (iter : core.ops.range.Range Std.Usize) (found : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done found)
  | some i =>
    let i1 ← Slice.index_usize listed i
    if i1 = nu
    then ok (cont (iter1, true))
    else ok (cont (iter1, found))

/-- [nunatak_stateless::party::lists]: loop 0:
    Source: 'nunatak-stateless/src/party.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.party.lists_loop
  (iter : core.ops.range.Range Std.Usize) (listed : Slice Std.U32)
  (nu : Std.U32) (found : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, found1) => party.lists_loop.body listed nu iter1 found1)
    (iter, found)

/-- [nunatak_stateless::party::lists]:
    Source: 'nunatak-stateless/src/party.rs' -/
def _root_.nunatak_stateless.party.lists (listed : Slice Std.U32) (nu : Std.U32) : Result Bool := do
  let i := Slice.len listed
  party.lists_loop { start := 0#usize, «end» := i } listed nu false

/-- [nunatak_stateless::party::lower_nonces_failed]: loop body 0:
    Source: 'nunatak-stateless/src/party.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.party.lower_nonces_failed_loop.body
  (keys1 : keys.Keys) (mu : Array Std.U8 64#usize)
  (others : Array Std.Usize 2#usize) (given : Slice link.Given)
  (listed : Slice Std.U32) (iter : core.ops.range.Range Std.U32) (ok1 : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.U32) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepU32 iter
  match o with
  | none => ok (done ok1)
  | some nu =>
    if ok1
    then
      let b ← party.lists listed nu
      if b
      then ok (cont (iter1, true))
      else
        let ok2 ← party.has_fact keys1 mu others given (link.Fact.High nu)
        ok (cont (iter1, ok2))
    else ok (cont (iter1, false))

/-- [nunatak_stateless::party::lower_nonces_failed]: loop 0:
    Source: 'nunatak-stateless/src/party.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.party.lower_nonces_failed_loop
  (iter : core.ops.range.Range Std.U32) (keys1 : keys.Keys)
  (mu : Array Std.U8 64#usize) (others : Array Std.Usize 2#usize)
  (given : Slice link.Given) (listed : Slice Std.U32) (ok1 : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, ok2) => party.lower_nonces_failed_loop.body keys1 mu others
      given listed iter1 ok2)
    (iter, ok1)

/-- [nunatak_stateless::party::lower_nonces_failed]:
    Source: 'nunatak-stateless/src/party.rs' -/
def _root_.nunatak_stateless.party.lower_nonces_failed
  (keys1 : keys.Keys) (mu : Array Std.U8 64#usize)
  (others : Array Std.Usize 2#usize) (given : Slice link.Given)
  (listed : Slice Std.U32) :
  Result Bool
  := do
  let i := Slice.len listed
  let i1 ← i - 1#usize
  let greatest ← Slice.index_usize listed i1
  party.lower_nonces_failed_loop { start := 0#u32, «end» := greatest } keys1 mu
    others given listed true

/-- [nunatak_stateless::party::lower_attempts_failed]: loop body 0:
    Source: 'nunatak-stateless/src/party.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.party.lower_attempts_failed_loop.body
  (keys1 : keys.Keys) (mu : Array Std.U8 64#usize)
  (others : Array Std.Usize 2#usize) (given : Slice link.Given) (nu : Std.U32)
  (iter : core.ops.range.Range Std.U32) (ok1 : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.U32) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepU32 iter
  match o with
  | none => ok (done ok1)
  | some a =>
    if ok1
    then
      let ok2 ← party.has_fact keys1 mu others given (link.Fact.Low nu a)
      ok (cont (iter1, ok2))
    else ok (cont (iter1, false))

/-- [nunatak_stateless::party::lower_attempts_failed]: loop 0:
    Source: 'nunatak-stateless/src/party.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.party.lower_attempts_failed_loop
  (iter : core.ops.range.Range Std.U32) (keys1 : keys.Keys)
  (mu : Array Std.U8 64#usize) (others : Array Std.Usize 2#usize)
  (given : Slice link.Given) (nu : Std.U32) (ok1 : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, ok2) => party.lower_attempts_failed_loop.body keys1 mu others
      given nu iter1 ok2)
    (iter, ok1)

/-- [nunatak_stateless::party::lower_attempts_failed]:
    Source: 'nunatak-stateless/src/party.rs' -/
@[reducible]
def _root_.nunatak_stateless.party.lower_attempts_failed
  (keys1 : keys.Keys) (mu : Array Std.U8 64#usize)
  (others : Array Std.Usize 2#usize) (given : Slice link.Given) (nu : Std.U32)
  (first : Std.U32) :
  Result Bool
  := do
  party.lower_attempts_failed_loop { start := 0#u32, «end» := first } keys1 mu
    others given nu true

/-- [nunatak_stateless::party::first_attempt]: loop body 0:
    Source: 'nunatak-stateless/src/party.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.party.first_attempt_loop.body
  (v : alloc.vec.Vec (Std.U32 × Std.U32)) (nu : Std.U32)
  (iter : core.ops.range.Range Std.Usize) (first : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32) Std.U32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done first)
  | some j =>
    let (i, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.U32 ×
        Std.U32)) v j
    if i = nu
    then
      let (_, i1) ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.U32 ×
          Std.U32)) v j
      if i1 < first
      then
        let (_, first1) ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.U32 ×
            Std.U32)) v j
        ok (cont (iter1, first1))
      else ok (cont (iter1, first))
    else ok (cont (iter1, first))

/-- [nunatak_stateless::party::first_attempt]: loop 0:
    Source: 'nunatak-stateless/src/party.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.party.first_attempt_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Std.U32 × Std.U32)) (nu : Std.U32) (first : Std.U32) :
  Result Std.U32
  := do
  loop
    (fun (iter1, first1) => party.first_attempt_loop.body v nu iter1 first1)
    (iter, first)

/-- [nunatak_stateless::party::first_attempt]:
    Source: 'nunatak-stateless/src/party.rs' -/
def _root_.nunatak_stateless.party.first_attempt
  (session : link.Session) (nu : Std.U32) : Result Std.U32 := do
  let i := alloc.vec.Vec.len session.items
  party.first_attempt_loop { start := 0#usize, «end» := i } session.items nu
    params.LIMIT

/-- [nunatak_stateless::party::rounding_of]:
    Source: 'nunatak-stateless/src/party.rs' -/
def _root_.nunatak_stateless.party.rounding_of (fact : link.Fact) : Result (alloc.vec.Vec Std.U8) := do
  match fact with
  | link.Fact.Rounding _ g => alloc.vec.CloneVec.clone core.clone.CloneU8 g
  | link.Fact.Low _ _ => ok (alloc.vec.Vec.new Std.U8)
  | link.Fact.High _ => ok (alloc.vec.Vec.new Std.U8)

/-- [nunatak_stateless::party::gives_rounding]:
    Source: 'nunatak-stateless/src/party.rs' -/
def _root_.nunatak_stateless.party.gives_rounding
  (keys1 : keys.Keys) (mu : Array Std.U8 64#usize)
  (others : Array Std.Usize 2#usize) (g : link.Given) (nu : Std.U32) :
  Result Bool
  := do
  match g.fact with
  | link.Fact.Rounding n _ =>
    if n = nu
    then party.holds keys1 mu others g
    else ok false
  | link.Fact.Low _ _ => ok false
  | link.Fact.High _ => ok false

/-- [nunatak_stateless::party::rounding_place]: loop body 0:
    Source: 'nunatak-stateless/src/party.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.party.rounding_place_loop.body
  (keys1 : keys.Keys) (mu : Array Std.U8 64#usize)
  (others : Array Std.Usize 2#usize) (given : Slice link.Given) (nu : Std.U32)
  (iter : core.ops.range.Range Std.Usize) (found : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done found)
  | some j =>
    let i := Slice.len given
    if found = i
    then
      let g ← Slice.index_usize given j
      let b ← party.gives_rounding keys1 mu others g nu
      if b
      then ok (cont (iter1, j))
      else ok (cont (iter1, found))
    else ok (cont (iter1, found))

/-- [nunatak_stateless::party::rounding_place]: loop 0:
    Source: 'nunatak-stateless/src/party.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.party.rounding_place_loop
  (iter : core.ops.range.Range Std.Usize) (keys1 : keys.Keys)
  (mu : Array Std.U8 64#usize) (others : Array Std.Usize 2#usize)
  (given : Slice link.Given) (nu : Std.U32) (found : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, found1) => party.rounding_place_loop.body keys1 mu others
      given nu iter1 found1)
    (iter, found)

/-- [nunatak_stateless::party::rounding_place]:
    Source: 'nunatak-stateless/src/party.rs' -/
def _root_.nunatak_stateless.party.rounding_place
  (keys1 : keys.Keys) (mu : Array Std.U8 64#usize)
  (others : Array Std.Usize 2#usize) (given : Slice link.Given) (nu : Std.U32)
  :
  Result Std.Usize
  := do
  let found := Slice.len given
  let i := Slice.len given
  party.rounding_place_loop { start := 0#usize, «end» := i } keys1 mu others
    given nu found

/-- [nunatak_stateless::party::nonce_facts]:
    Source: 'nunatak-stateless/src/party.rs' -/
def _root_.nunatak_stateless.party.nonce_facts
  (keys1 : keys.Keys) (session : link.Session) (mu : Array Std.U8 64#usize)
  (others : Array Std.Usize 2#usize) (given : Slice link.Given) (nu : Std.U32)
  (gs : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (Bool × (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  := do
  let found ← party.rounding_place keys1 mu others given nu
  let i := Slice.len given
  if found = i
  then ok (false, gs)
  else
    let g ← Slice.index_usize given found
    let v ← party.rounding_of g.fact
    let gs1 ← alloc.vec.Vec.push gs v
    let i1 ← party.first_attempt session nu
    let b ← party.lower_attempts_failed keys1 mu others given nu i1
    ok (b, gs1)

/-- [nunatak_stateless::party::all_hold]: loop body 0:
    Source: 'nunatak-stateless/src/party.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.party.all_hold_loop.body
  (keys1 : keys.Keys) (mu : Array Std.U8 64#usize)
  (others : Array Std.Usize 2#usize) (given : Slice link.Given)
  (iter : core.ops.range.Range Std.Usize) (ok1 : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done ok1)
  | some j =>
    if ok1
    then
      let g ← Slice.index_usize given j
      let ok2 ← party.holds keys1 mu others g
      ok (cont (iter1, ok2))
    else ok (cont (iter1, false))

/-- [nunatak_stateless::party::all_hold]: loop 0:
    Source: 'nunatak-stateless/src/party.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.party.all_hold_loop
  (iter : core.ops.range.Range Std.Usize) (keys1 : keys.Keys)
  (mu : Array Std.U8 64#usize) (others : Array Std.Usize 2#usize)
  (given : Slice link.Given) (ok1 : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, ok2) => party.all_hold_loop.body keys1 mu others given iter1
      ok2)
    (iter, ok1)

/-- [nunatak_stateless::party::all_hold]:
    Source: 'nunatak-stateless/src/party.rs' -/
def _root_.nunatak_stateless.party.all_hold
  (keys1 : keys.Keys) (mu : Array Std.U8 64#usize)
  (others : Array Std.Usize 2#usize) (given : Slice link.Given) :
  Result Bool
  := do
  let i := Slice.len given
  party.all_hold_loop { start := 0#usize, «end» := i } keys1 mu others given
    true

/-- [nunatak_stateless::party::others_of]: loop body 0:
    Source: 'nunatak-stateless/src/party.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.party.others_of_loop.body
  (session : link.Session) (me : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (others : Array Std.Usize 2#usize)
  (k : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.Usize
    2#usize) × Std.Usize) (Array Std.Usize 2#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done others)
  | some i =>
    let i1 ← Array.index_usize session.roles i
    if i1 != me
    then
      let i2 ← Array.index_usize session.roles i
      let a ← Array.update others k i2
      let k1 ← k + 1#usize
      ok (cont (iter1, a, k1))
    else ok (cont (iter1, others, k))

/-- [nunatak_stateless::party::others_of]: loop 0:
    Source: 'nunatak-stateless/src/party.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.party.others_of_loop
  (iter : core.ops.range.Range Std.Usize) (session : link.Session)
  (me : Std.Usize) (others : Array Std.Usize 2#usize) (k : Std.Usize) :
  Result (Array Std.Usize 2#usize)
  := do
  loop
    (fun (iter1, others1, k1) => party.others_of_loop.body session me iter1
      others1 k1)
    (iter, others, k)

/-- [nunatak_stateless::party::others_of]:
    Source: 'nunatak-stateless/src/party.rs' -/
def _root_.nunatak_stateless.party.others_of
  (session : link.Session) (me : Std.Usize) :
  Result (Array Std.Usize 2#usize)
  := do
  let others := Array.repeat 2#usize 0#usize
  party.others_of_loop { start := 0#usize, «end» := 3#usize } session me others
    0#usize

/-- [nunatak_stateless::party::needed_facts]: loop body 0:
    Source: 'nunatak-stateless/src/party.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.party.needed_facts_loop.body
  (i : Std.Usize) (a : Array Std.U8 64#usize)
  (a1 : Array (Array Std.U8 32#usize) 4#usize)
  (a2 : Array (Array Std.U8 32#usize) 4#usize) (a3 : Array Bool 4#usize)
  (a4 : Array (Array Std.U8 64#usize) 4#usize) (a5 : Array Std.U8 32#usize)
  (a6 : Array (alloc.vec.Vec Std.U32) 4#usize) (v : alloc.vec.Vec Std.U8)
  (pk : mldsa.verify.PublicKey) (v1 : alloc.vec.Vec Std.I32)
  (a7 : Array (Array (alloc.vec.Vec (Array Std.U32 9#usize)) 4#usize) 4#usize)
  (i1 : Std.U32) (session : link.Session) (mu : Array Std.U8 64#usize)
  (given : Slice link.Given) (others : Array Std.Usize 2#usize)
  (listed : alloc.vec.Vec Std.U32) (iter : core.ops.range.Range Std.Usize)
  (gs : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (ok1 : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8)) × Bool) ((alloc.vec.Vec (alloc.vec.Vec Std.U8)) ×
    Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (gs, ok1))
  | some i2 =>
    if ok1
    then
      let i3 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
          listed i2
      let (ok2, gs1) ←
        party.nonce_facts
          {
            me := i,
            kd := a,
            seeds := a1,
            pair := a2,
            lacks := a3,
            names := a4,
            cookie := a5,
            pieces := a6,
            pk := v,
            «public» := pk,
            t0 := v1,
            key_tags := a7,
            rules := i1
          } session mu others given i3 gs
      ok (cont (iter1, gs1, ok2))
    else ok (cont (iter1, gs, false))

/-- [nunatak_stateless::party::needed_facts]: loop 0:
    Source: 'nunatak-stateless/src/party.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.party.needed_facts_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (a : Array Std.U8 64#usize) (a1 : Array (Array Std.U8 32#usize) 4#usize)
  (a2 : Array (Array Std.U8 32#usize) 4#usize) (a3 : Array Bool 4#usize)
  (a4 : Array (Array Std.U8 64#usize) 4#usize) (a5 : Array Std.U8 32#usize)
  (a6 : Array (alloc.vec.Vec Std.U32) 4#usize) (v : alloc.vec.Vec Std.U8)
  (pk : mldsa.verify.PublicKey) (v1 : alloc.vec.Vec Std.I32)
  (a7 : Array (Array (alloc.vec.Vec (Array Std.U32 9#usize)) 4#usize) 4#usize)
  (i1 : Std.U32) (session : link.Session) (mu : Array Std.U8 64#usize)
  (given : Slice link.Given) (others : Array Std.Usize 2#usize)
  (listed : alloc.vec.Vec Std.U32) (gs : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (ok1 : Bool) :
  Result ((alloc.vec.Vec (alloc.vec.Vec Std.U8)) × Bool)
  := do
  loop
    (fun (iter1, gs1, ok2) => party.needed_facts_loop.body i a a1 a2 a3 a4 a5
      a6 v pk v1 a7 i1 session mu given others listed iter1 gs1 ok2)
    (iter, gs, ok1)

/-- [nunatak_stateless::party::needed_facts]:
    Source: 'nunatak-stateless/src/party.rs' -/
def _root_.nunatak_stateless.party.needed_facts
  (keys1 : keys.Keys) (session : link.Session) (mu : Array Std.U8 64#usize)
  (given : Slice link.Given) :
  Result (core.result.Result (alloc.vec.Vec (alloc.vec.Vec Std.U8)) Abort)
  := do
  let others ← party.others_of session keys1.me
  let b ← party.all_hold keys1 mu others given
  if b
  then
    let listed ← link.Session.nonces session
    let i := alloc.vec.Vec.len listed
    let gs := alloc.vec.Vec.with_capacity (alloc.vec.Vec Std.U8) i
    let i1 := alloc.vec.Vec.len listed
    let (gs1, ok1) ←
      party.needed_facts_loop { start := 0#usize, «end» := i1 } keys1.me
        keys1.kd keys1.seeds keys1.pair keys1.lacks keys1.names keys1.cookie
        keys1.pieces keys1.pk keys1.public keys1.t0 keys1.key_tags keys1.rules
        session mu given others listed gs true
    if ok1
    then
      let s := alloc.vec.Vec.deref listed
      let b1 ← party.lower_nonces_failed keys1 mu others given s
      if b1
      then ok (core.result.Result.Ok gs1)
      else ok (core.result.Result.Err Abort.Fact)
    else ok (core.result.Result.Err Abort.Fact)
  else ok (core.result.Result.Err Abort.Fact)

/-- [nunatak_stateless::party::{nunatak_stateless::party::Run}::shared_planes]: loop body 0:
    Source: 'nunatak-stateless/src/party.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.party.Run.shared_planes_loop.body
  (xs : Array (alloc.vec.Vec Std.U64) 4#usize) (shifts : Slice Std.U64)
  (b : Std.Usize) (d : Std.Usize) (f : Std.Usize) (attempts : Bool)
  (constant : Std.U64) (mask : Std.U64) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some c =>
    let v1 ← Array.index_usize xs d
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) v1 c
    let i1 ← pieces.index i b
    let i2 ← lift (UScalar.cast .U64 i1)
    let v2 ← Array.index_usize xs f
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) v2 c
    let i4 ← pieces.index i3 b
    let i5 ← lift (UScalar.cast .U64 i4)
    let i6 ← i2 + i5
    let sum ← i6 + constant
    let sum1 ←
      if attempts
      then
        do
        let i7 ← Slice.index_usize shifts c
        let i8 ← pieces.index i7 b
        let i9 ← lift (UScalar.cast .U64 i8)
        sum + i9
      else ok sum
    let i7 ← lift (sum1 &&& mask)
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32) v
        c
    let i8 ← lift (UScalar.cast .U32 i7)
    let v3 := index_mut_back i8
    ok (cont (iter1, v3))

/-- [nunatak_stateless::party::{nunatak_stateless::party::Run}::shared_planes]: loop 0:
    Source: 'nunatak-stateless/src/party.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.party.Run.shared_planes_loop
  (iter : core.ops.range.Range Std.Usize)
  (xs : Array (alloc.vec.Vec Std.U64) 4#usize) (shifts : Slice Std.U64)
  (b : Std.Usize) (d : Std.Usize) (f : Std.Usize) (attempts : Bool)
  (constant : Std.U64) (mask : Std.U64) (v : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, v1) => party.Run.shared_planes_loop.body xs shifts b d f
      attempts constant mask iter1 v1)
    (iter, v)

/-- [nunatak_stateless::party::{nunatak_stateless::party::Run}::shared_planes]:
    Source: 'nunatak-stateless/src/party.rs' -/
def _root_.nunatak_stateless.party.Run.shared_planes
  (self : party.Run) (xs : Array (alloc.vec.Vec Std.U64) 4#usize)
  (shifts : Slice Std.U64) (b : Std.Usize) (width : Std.Usize) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U64))
  := do
  let d ← Array.index_usize self.parties 0#usize
  let f ← link.Session.fourth self.session
  let attempts ←
    link.Kind.Insts.CoreCmpPartialEqKind.eq self.session.kind
      link.Kind.Attempts
  let constant ← if attempts
                 then ok 2#u64
                 else ok 1#u64
  let i ← 1#u64 <<< width
  let mask ← i - 1#u64
  let n ← 64#usize * self.words
  let v ← alloc.vec.from_elem core.clone.CloneU32 0#u32 n
  let v1 ←
    party.Run.shared_planes_loop { start := 0#usize, «end» := n } xs shifts b d
      f attempts constant mask v
  let s := alloc.vec.Vec.deref v1
  let planes ← adder.slice s width
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes) v1
  ok planes

/-- [nunatak_stateless::party::widen_piece]: loop body 0:
    Source: 'nunatak-stateless/src/party.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.party.widen_piece_loop.body
  (y : Slice Std.U32) (dither : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    let i ← Slice.index_usize y c
    let i1 ← lift (UScalar.cast .U64 i)
    let i2 ← 8#u64 * i1
    let i3 ← Slice.index_usize dither c
    let i4 ← lift (UScalar.cast .U64 i3)
    let x ← i2 + i4
    let out1 ← alloc.vec.Vec.push out x
    ok (cont (iter1, out1))

/-- [nunatak_stateless::party::widen_piece]: loop 0:
    Source: 'nunatak-stateless/src/party.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.party.widen_piece_loop
  (iter : core.ops.range.Range Std.Usize) (y : Slice Std.U32)
  (dither : Slice Std.U8) (out : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, out1) => party.widen_piece_loop.body y dither iter1 out1)
    (iter, out)

/-- [nunatak_stateless::party::widen_piece]:
    Source: 'nunatak-stateless/src/party.rs' -/
@[reducible]
def _root_.nunatak_stateless.party.widen_piece
  (y : Slice Std.U32) (dither : Slice Std.U8) (out : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  party.widen_piece_loop { start := 0#usize, «end» := params.NONCE_LEN } y
    dither out

/-- [nunatak_stateless::party::{nunatak_stateless::party::Run}::nonce_summands]: loop body 0:
    Source: 'nunatak-stateless/src/party.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.party.Run.nonce_summands_loop.body
  (i : Std.Usize) (v : alloc.vec.Vec party.NonceHeld) (k : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (xs : Array (alloc.vec.Vec Std.U64) 4#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (alloc.vec.Vec
    Std.U64) 4#usize)) (Array (alloc.vec.Vec Std.U64) 4#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done xs)
  | some j =>
    if j != i
    then
      let nh ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          party.NonceHeld) v k
      let v1 ← Array.index_usize nh.y j
      let s := alloc.vec.Vec.deref v1
      let nh1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          party.NonceHeld) v k
      let v2 ← Array.index_usize nh1.dither j
      let s1 := alloc.vec.Vec.deref v2
      let (v3, index_mut_back) ← Array.index_mut_usize xs j
      let v4 ← party.widen_piece s s1 v3
      let a := index_mut_back v4
      ok (cont (iter1, a))
    else ok (cont (iter1, xs))

/-- [nunatak_stateless::party::{nunatak_stateless::party::Run}::nonce_summands]: loop 0:
    Source: 'nunatak-stateless/src/party.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.party.Run.nonce_summands_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (v : alloc.vec.Vec party.NonceHeld)
  (xs : Array (alloc.vec.Vec Std.U64) 4#usize) (k : Std.Usize) :
  Result (Array (alloc.vec.Vec Std.U64) 4#usize)
  := do
  loop
    (fun (iter1, xs1) => party.Run.nonce_summands_loop.body i v k iter1 xs1)
    (iter, xs)

/-- [nunatak_stateless::party::{nunatak_stateless::party::Run}::nonce_summands]:
    Source: 'nunatak-stateless/src/party.rs' -/
def _root_.nunatak_stateless.party.Run.nonce_summands
  (self : party.Run) (i : Std.Usize)
  (xs : Array (alloc.vec.Vec Std.U64) 4#usize) :
  Result (Array (alloc.vec.Vec Std.U64) 4#usize)
  := do
  let (i1, _) ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.U32 ×
      Std.U32)) self.session.items i
  let k ← party.Run.nonce_place self i1
  party.Run.nonce_summands_loop { start := 0#usize, «end» := params.PARTIES }
    self.me self.nonces xs k

/-- [nunatak_stateless::party::{nunatak_stateless::party::Run}::commit_summands]: loop body 0:
    Source: 'nunatak-stateless/src/party.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.party.Run.commit_summands_loop.body
  (i : Std.Usize) (a : Array Std.U8 64#usize) (keys1 : keys.Keys)
  (nu : Std.U32) (a1 : Std.U32) (iter : core.ops.range.Range Std.Usize)
  (xs : Array (alloc.vec.Vec Std.U64) 4#usize)
  (xi2 : Array (alloc.vec.Vec Std.U32) 4#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (alloc.vec.Vec
    Std.U64) 4#usize) × (Array (alloc.vec.Vec Std.U32) 4#usize)) (keys.Keys ×
    (Array (alloc.vec.Vec Std.U64) 4#usize) × (Array (alloc.vec.Vec Std.U32)
    4#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (keys1, xs, xi2))
  | some j =>
    if j != i
    then
      let a2 ← Array.index_usize keys1.seeds j
      let nonce ← pieces.Nonce.expand a2 keys1.kd a nu
      let a3 ← Array.index_usize keys1.seeds j
      let masks ← pieces.Masks.expand a3 keys1.kd a nu a1
      let x ← pieces.commit_piece keys1.public.a nonce masks
      let s := alloc.vec.Vec.deref x
      let v ← pieces.commit_xi s
      massert (j < 4#usize)
      let (v1, index_mut_back) ← Array.index_mut_usize xi2 j
      let xi21 := index_mut_back v1
      let a4 ← Array.update xi21 j v
      let (v2, index_mut_back1) ← Array.index_mut_usize xs j
      let s1 := alloc.vec.Vec.deref x
      let v3 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU64 v2 s1
      let _ ←
        alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
          U64.Insts.ZeroizeDefaultIsZeroes) x
      let a5 := index_mut_back1 v3
      ok (cont (iter1, a5, a4))
    else ok (cont (iter1, xs, xi2))

/-- [nunatak_stateless::party::{nunatak_stateless::party::Run}::commit_summands]: loop 0:
    Source: 'nunatak-stateless/src/party.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.party.Run.commit_summands_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (a : Array Std.U8 64#usize) (keys1 : keys.Keys)
  (xs : Array (alloc.vec.Vec Std.U64) 4#usize) (nu : Std.U32) (a1 : Std.U32)
  (xi2 : Array (alloc.vec.Vec Std.U32) 4#usize) :
  Result (keys.Keys × (Array (alloc.vec.Vec Std.U64) 4#usize) × (Array
    (alloc.vec.Vec Std.U32) 4#usize))
  := do
  loop
    (fun (iter1, xs1, xi21) => party.Run.commit_summands_loop.body i a keys1 nu
      a1 iter1 xs1 xi21)
    (iter, xs, xi2)

/-- [nunatak_stateless::party::{nunatak_stateless::party::Run}::commit_summands]:
    Source: 'nunatak-stateless/src/party.rs' -/
def _root_.nunatak_stateless.party.Run.commit_summands
  (self : party.Run) (keys1 : keys.Keys) (i : Std.Usize)
  (xs : Array (alloc.vec.Vec Std.U64) 4#usize) (shifts : alloc.vec.Vec Std.U64)
  :
  Result (party.Run × (Array (alloc.vec.Vec Std.U64) 4#usize) × (alloc.vec.Vec
    Std.U64))
  := do
  let (nu, a) ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.U32 ×
      Std.U32)) self.session.items i
  let k ← party.Run.nonce_place self nu
  let (keys2, xs1, xi2) ←
    party.Run.commit_summands_loop
      { start := 0#usize, «end» := params.PARTIES } self.me self.mu keys1 xs nu
      a
      (Array.make 4#usize [
        alloc.vec.Vec.new Std.U32, alloc.vec.Vec.new Std.U32, alloc.vec.Vec.new
        Std.U32, alloc.vec.Vec.new Std.U32
        ])
  let v ← alloc.vec.Vec.push self.xi2 xi2
  let b ←
    core.cmp.PartialEq.ne.trait_default adder.Role.Insts.CoreCmpPartialEqRole
      self.role adder.Role.Dealer
  if b
  then
    let nh ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        party.NonceHeld) self.nonces k
    let s := alloc.vec.Vec.deref nh.g
    let s1 ← pieces.shift keys2.public.a s
    let s2 := alloc.vec.Vec.deref s1
    let shifts1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU64 shifts s2
    ok ({ self with xi2 := v }, xs1, shifts1)
  else ok ({ self with xi2 := v }, xs1, shifts)

/-- [nunatak_stateless::party::index_planes]: loop body 0:
    Source: 'nunatak-stateless/src/party.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.party.index_planes_loop.body
  (x : Slice Std.U64) (b : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some c =>
    let i ← Slice.index_usize x c
    let i1 ← pieces.index i b
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32) v
        c
    let v1 := index_mut_back i1
    ok (cont (iter1, v1))

/-- [nunatak_stateless::party::index_planes]: loop 0:
    Source: 'nunatak-stateless/src/party.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.party.index_planes_loop
  (iter : core.ops.range.Range Std.Usize) (x : Slice Std.U64) (b : Std.Usize)
  (v : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, v1) => party.index_planes_loop.body x b iter1 v1)
    (iter, v)

/-- [nunatak_stateless::party::index_planes]:
    Source: 'nunatak-stateless/src/party.rs' -/
def _root_.nunatak_stateless.party.index_planes
  (x : Slice Std.U64) (n : Std.Usize) (b : Std.Usize) (width : Std.Usize) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U64))
  := do
  let v ← alloc.vec.from_elem core.clone.CloneU32 0#u32 n
  let v1 ← party.index_planes_loop { start := 0#usize, «end» := n } x b v
  let s := alloc.vec.Vec.deref v1
  let planes ← adder.slice s width
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes) v1
  ok planes

/-- [nunatak_stateless::party::{nunatak_stateless::party::Run}::make_adder]: loop body 0:
    Source: 'nunatak-stateless/src/party.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.party.Run.make_adder_loop0.body
  (keys1 : keys.Keys) (iter : core.ops.range.Range Std.Usize)
  (self : party.Run) (xs : Array (alloc.vec.Vec Std.U64) 4#usize)
  (shifts : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × party.Run × (Array
    (alloc.vec.Vec Std.U64) 4#usize) × (alloc.vec.Vec Std.U64)) (party.Run ×
    (Array (alloc.vec.Vec Std.U64) 4#usize) × (alloc.vec.Vec Std.U64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, xs, shifts))
  | some i =>
    let (self1, xs1, shifts1) ←
      party.Run.commit_summands self keys1 i xs shifts
    ok (cont (iter1, self1, xs1, shifts1))

/-- [nunatak_stateless::party::{nunatak_stateless::party::Run}::make_adder]: loop 0:
    Source: 'nunatak-stateless/src/party.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.party.Run.make_adder_loop0
  (iter : core.ops.range.Range Std.Usize) (self : party.Run)
  (keys1 : keys.Keys) (xs : Array (alloc.vec.Vec Std.U64) 4#usize)
  (shifts : alloc.vec.Vec Std.U64) :
  Result (party.Run × (Array (alloc.vec.Vec Std.U64) 4#usize) × (alloc.vec.Vec
    Std.U64))
  := do
  loop
    (fun (iter1, self1, xs1, shifts1) => party.Run.make_adder_loop0.body keys1
      iter1 self1 xs1 shifts1)
    (iter, self, xs, shifts)

/-- [nunatak_stateless::party::{nunatak_stateless::party::Run}::make_adder]: loop body 1:
    Source: 'nunatak-stateless/src/party.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.party.Run.make_adder_loop1.body
  (iter : core.ops.range.Range Std.Usize)
  (xs : Array (alloc.vec.Vec Std.U64) 4#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (alloc.vec.Vec
    Std.U64) 4#usize)) Unit)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done ())
  | some j =>
    let (v, index_mut_back) ← Array.index_mut_usize xs j
    let v1 ←
      alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        U64.Insts.ZeroizeDefaultIsZeroes) v
    let a := index_mut_back v1
    ok (cont (iter1, a))

/-- [nunatak_stateless::party::{nunatak_stateless::party::Run}::make_adder]: loop 1:
    Source: 'nunatak-stateless/src/party.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.party.Run.make_adder_loop1
  (iter : core.ops.range.Range Std.Usize)
  (xs : Array (alloc.vec.Vec Std.U64) 4#usize) :
  Result Unit
  := do
  loop
    (fun (iter1, xs1) => party.Run.make_adder_loop1.body iter1 xs1)
    (iter, xs)

/-- [nunatak_stateless::party::{nunatak_stateless::party::Run}::make_adder]: loop body 2:
    Source: 'nunatak-stateless/src/party.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.party.Run.make_adder_loop2.body
  (k : link.Kind) (i : Std.U8) (a : Array Std.Usize 3#usize)
  (v : alloc.vec.Vec Std.U8) (v1 : alloc.vec.Vec (Std.U32 × Std.U32))
  (r : adder.Role) (i1 : Std.Usize) (a1 : Array Std.Usize 3#usize)
  (a2 : Array Std.U8 64#usize) (a3 : Array Std.U8 64#usize) (i2 : Std.Usize)
  (i3 : Std.Usize) (i4 : Std.Usize) (a4 : adder.Adder)
  (a5 : Array (Option (alloc.vec.Vec Std.U8)) 3#usize) (b : Bool)
  (v2 : alloc.vec.Vec party.NonceHeld)
  (v3 : alloc.vec.Vec (Array (alloc.vec.Vec Std.U32) 4#usize))
  (a6 : Array Std.U8 64#usize) (a7 : Array Std.U8 32#usize)
  (a8 : Array Std.U8 32#usize)
  (p : (nunatak.field.Gf256 × nunatak.field.Gf256)) (b1 : wiped.Bytes)
  (a9 : Array Std.U8 64#usize)
  (p1 : (nunatak.field.Gf256 × nunatak.field.Gf256)) (b2 : wiped.Bytes)
  (a10 : Array Std.U8 32#usize) (v4 : alloc.vec.Vec (Array Std.U32 9#usize))
  (v5 : alloc.vec.Vec party.Attempt) (v6 : alloc.vec.Vec (Option Std.Usize))
  (v7 : alloc.vec.Vec link.Fact) (i5 : Std.Usize)
  (o : Option (alloc.vec.Vec Std.U8)) (iter : core.ops.range.Range Std.Usize)
  (xs : Array (alloc.vec.Vec Std.U64) 4#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (alloc.vec.Vec
    Std.U64) 4#usize)) (Array (alloc.vec.Vec Std.U64) 4#usize))
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none => ok (done xs)
  | some i6 =>
    let xs1 ←
      party.Run.nonce_summands
        {
          session :=
            { kind := k, plan := i, roles := a, message := v, items := v1 },
          role := r,
          me := i1,
          parties := a1,
          mu := a2,
          view := a3,
          round := i2,
          exchanges := i3,
          words := i4,
          adder := a4,
          sent := a5,
          done := b,
          nonces := v2,
          xi2 := v3,
          top_view := a6,
          salt := a7,
          dealer_salt := a8,
          other_pair := p,
          other_coins := b1,
          other_view := a9,
          dealer_pair := p1,
          dealer_coins := b2,
          eta_mac := a10,
          dealer_tags := v4,
          attempts := v5,
          passes := v6,
          report := v7,
          reported_until := i5,
          signature := o
        } i6 xs
    ok (cont (iter1, xs1))

/-- [nunatak_stateless::party::{nunatak_stateless::party::Run}::make_adder]: loop 2:
    Source: 'nunatak-stateless/src/party.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.party.Run.make_adder_loop2
  (iter : core.ops.range.Range Std.Usize) (k : link.Kind) (i : Std.U8)
  (a : Array Std.Usize 3#usize) (v : alloc.vec.Vec Std.U8)
  (v1 : alloc.vec.Vec (Std.U32 × Std.U32)) (r : adder.Role) (i1 : Std.Usize)
  (a1 : Array Std.Usize 3#usize) (a2 : Array Std.U8 64#usize)
  (a3 : Array Std.U8 64#usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (i4 : Std.Usize) (a4 : adder.Adder)
  (a5 : Array (Option (alloc.vec.Vec Std.U8)) 3#usize) (b : Bool)
  (v2 : alloc.vec.Vec party.NonceHeld)
  (v3 : alloc.vec.Vec (Array (alloc.vec.Vec Std.U32) 4#usize))
  (a6 : Array Std.U8 64#usize) (a7 : Array Std.U8 32#usize)
  (a8 : Array Std.U8 32#usize)
  (p : (nunatak.field.Gf256 × nunatak.field.Gf256)) (b1 : wiped.Bytes)
  (a9 : Array Std.U8 64#usize)
  (p1 : (nunatak.field.Gf256 × nunatak.field.Gf256)) (b2 : wiped.Bytes)
  (a10 : Array Std.U8 32#usize) (v4 : alloc.vec.Vec (Array Std.U32 9#usize))
  (v5 : alloc.vec.Vec party.Attempt) (v6 : alloc.vec.Vec (Option Std.Usize))
  (v7 : alloc.vec.Vec link.Fact) (i5 : Std.Usize)
  (o : Option (alloc.vec.Vec Std.U8))
  (xs : Array (alloc.vec.Vec Std.U64) 4#usize) :
  Result (Array (alloc.vec.Vec Std.U64) 4#usize)
  := do
  loop
    (fun (iter1, xs1) => party.Run.make_adder_loop2.body k i a v v1 r i1 a1 a2
      a3 i2 i3 i4 a4 a5 b v2 v3 a6 a7 a8 p b1 a9 p1 b2 a10 v4 v5 v6 v7 i5 o
      iter1 xs1)
    (iter, xs)

/-- [nunatak_stateless::party::{nunatak_stateless::party::Run}::make_adder]: loop body 3:
    Source: 'nunatak-stateless/src/party.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.party.Run.make_adder_loop3.body
  (iter : core.ops.range.Range Std.Usize)
  (xs : Array (alloc.vec.Vec Std.U64) 4#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (alloc.vec.Vec
    Std.U64) 4#usize)) Unit)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done ())
  | some j =>
    let (v, index_mut_back) ← Array.index_mut_usize xs j
    let v1 ←
      alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        U64.Insts.ZeroizeDefaultIsZeroes) v
    let a := index_mut_back v1
    ok (cont (iter1, a))

/-- [nunatak_stateless::party::{nunatak_stateless::party::Run}::make_adder]: loop 3:
    Source: 'nunatak-stateless/src/party.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.party.Run.make_adder_loop3
  (iter : core.ops.range.Range Std.Usize)
  (xs : Array (alloc.vec.Vec Std.U64) 4#usize) :
  Result Unit
  := do
  loop
    (fun (iter1, xs1) => party.Run.make_adder_loop3.body iter1 xs1)
    (iter, xs)

/-- [nunatak_stateless::party::{nunatak_stateless::party::Run}::make_adder]:
    Source: 'nunatak-stateless/src/party.rs' -/
def _root_.nunatak_stateless.party.Run.make_adder
  (self : party.Run) (keys1 : keys.Keys) (which : Std.Usize) :
  Result (adder.Adder × party.Run)
  := do
  let plan ← adder.plan_of which
  let e1 ← Array.index_usize self.parties 1#usize
  let e2 ← Array.index_usize self.parties 2#usize
  let width ← adder.Plan.width plan
  let n ← 64#usize * self.words
  let v := alloc.vec.Vec.with_capacity Std.U64 n
  let v1 := alloc.vec.Vec.with_capacity Std.U64 n
  let v2 := alloc.vec.Vec.with_capacity Std.U64 n
  let v3 := alloc.vec.Vec.with_capacity Std.U64 n
  let b ←
    link.Kind.Insts.CoreCmpPartialEqKind.eq self.session.kind
      link.Kind.Attempts
  if b
  then
    let i := alloc.vec.Vec.len self.session.items
    let v4 :=
      alloc.vec.Vec.with_capacity (Array (alloc.vec.Vec Std.U32) 4#usize) i
    let i1 := alloc.vec.Vec.len self.session.items
    let (self1, xs, shifts) ←
      party.Run.make_adder_loop0 { start := 0#usize, «end» := i1 }
        { self with xi2 := v4 } keys1 (Array.make 4#usize [ v, v1, v2, v3 ])
        (alloc.vec.Vec.new Std.U64)
    let b1 ←
      core.cmp.PartialEq.ne.trait_default adder.Role.Insts.CoreCmpPartialEqRole
        self1.role adder.Role.Second
    let ia ←
      if b1
      then
        do
        let v5 ← Array.index_usize xs e2
        let s := alloc.vec.Vec.deref v5
        party.index_planes s n plan.low width
      else ok (alloc.vec.Vec.new (alloc.vec.Vec Std.U64))
    let b2 ←
      core.cmp.PartialEq.ne.trait_default adder.Role.Insts.CoreCmpPartialEqRole
        self1.role adder.Role.First
    let ib ←
      if b2
      then
        do
        let v5 ← Array.index_usize xs e1
        let s := alloc.vec.Vec.deref v5
        party.index_planes s n plan.low width
      else ok (alloc.vec.Vec.new (alloc.vec.Vec Std.U64))
    let b3 ←
      core.cmp.PartialEq.ne.trait_default adder.Role.Insts.CoreCmpPartialEqRole
        self1.role adder.Role.Dealer
    let r ←
      if b3
      then
        let s := alloc.vec.Vec.deref shifts
        party.Run.shared_planes self1 xs s plan.low width
      else ok (alloc.vec.Vec.new (alloc.vec.Vec Std.U64))
    party.Run.make_adder_loop1 { start := 0#usize, «end» := params.PARTIES } xs
    let b4 ←
      core.cmp.PartialEq.ne.trait_default adder.Role.Insts.CoreCmpPartialEqRole
        self1.role adder.Role.Second
    let (keys2, seed_a) ←
      if b4
      then
        do
        let seed_a1 ← Array.index_usize keys1.seeds e2
        ok (keys1, seed_a1)
      else let seed_a1 := Array.repeat 32#usize 0#u8
           ok (keys1, seed_a1)
    let b5 ←
      core.cmp.PartialEq.ne.trait_default adder.Role.Insts.CoreCmpPartialEqRole
        self1.role adder.Role.First
    let seed_b ←
      if b5
      then Array.index_usize keys2.seeds e1
      else ok (Array.repeat 32#usize 0#u8)
    let a ← adder.Adder.new which self1.role self1.words seed_a seed_b ia ib r
    ok (a, self1)
  else
    let i := alloc.vec.Vec.len self.session.items
    let xs ←
      party.Run.make_adder_loop2 { start := 0#usize, «end» := i }
        self.session.kind self.session.plan self.session.roles
        self.session.message self.session.items self.role self.me self.parties
        self.mu self.view self.round self.exchanges self.words self.adder
        self.sent self.done self.nonces self.xi2 self.top_view self.salt
        self.dealer_salt self.other_pair self.other_coins self.other_view
        self.dealer_pair self.dealer_coins self.eta_mac self.dealer_tags
        self.attempts self.passes self.report self.reported_until
        self.signature (Array.make 4#usize [ v, v1, v2, v3 ])
    let b1 ←
      core.cmp.PartialEq.ne.trait_default adder.Role.Insts.CoreCmpPartialEqRole
        self.role adder.Role.Second
    let ia ←
      if b1
      then
        do
        let v4 ← Array.index_usize xs e2
        let s := alloc.vec.Vec.deref v4
        party.index_planes s n plan.low width
      else ok (alloc.vec.Vec.new (alloc.vec.Vec Std.U64))
    let b2 ←
      core.cmp.PartialEq.ne.trait_default adder.Role.Insts.CoreCmpPartialEqRole
        self.role adder.Role.First
    let ib ←
      if b2
      then
        do
        let v4 ← Array.index_usize xs e1
        let s := alloc.vec.Vec.deref v4
        party.index_planes s n plan.low width
      else ok (alloc.vec.Vec.new (alloc.vec.Vec Std.U64))
    let b3 ←
      core.cmp.PartialEq.ne.trait_default adder.Role.Insts.CoreCmpPartialEqRole
        self.role adder.Role.Dealer
    let r ←
      if b3
      then
        let s := alloc.vec.Vec.deref (alloc.vec.Vec.new Std.U64)
        party.Run.shared_planes self xs s plan.low width
      else ok (alloc.vec.Vec.new (alloc.vec.Vec Std.U64))
    party.Run.make_adder_loop3 { start := 0#usize, «end» := params.PARTIES } xs
    let b4 ←
      core.cmp.PartialEq.ne.trait_default adder.Role.Insts.CoreCmpPartialEqRole
        self.role adder.Role.Second
    let (keys2, seed_a) ←
      if b4
      then
        do
        let seed_a1 ← Array.index_usize keys1.seeds e2
        ok (keys1, seed_a1)
      else let seed_a1 := Array.repeat 32#usize 0#u8
           ok (keys1, seed_a1)
    let b5 ←
      core.cmp.PartialEq.ne.trait_default adder.Role.Insts.CoreCmpPartialEqRole
        self.role adder.Role.First
    let seed_b ←
      if b5
      then Array.index_usize keys2.seeds e1
      else ok (Array.repeat 32#usize 0#u8)
    let a ← adder.Adder.new which self.role self.words seed_a seed_b ia ib r
    ok (a, self)

/-- [nunatak_stateless::party::tagged]:
    Source: 'nunatak-stateless/src/party.rs' -/
def _root_.nunatak_stateless.party.tagged
  (keys1 : keys.Keys) (session : link.Session) (role : adder.Role) :
  Result Bool
  := do
  let b ← adder.Role.Insts.CoreCmpPartialEqRole.eq role adder.Role.First
  let shown ←
    if b
    then Array.index_usize session.roles 2#usize
    else Array.index_usize session.roles 1#usize
  let b1 ←
    core.cmp.PartialEq.ne.trait_default link.Kind.Insts.CoreCmpPartialEqKind
      session.kind link.Kind.Attempts
  if b1
  then ok true
  else
    let b2 ← adder.Role.Insts.CoreCmpPartialEqRole.eq role adder.Role.Dealer
    if b2
    then ok true
    else
      let i ← Array.index_usize session.roles 0#usize
      let a ← Array.index_usize keys1.key_tags shown
      let v ← Array.index_usize a i
      let b3 ← alloc.vec.Vec.is_empty Global v
      ok (¬ b3)

/-- [nunatak_stateless::party::paired]:
    Source: 'nunatak-stateless/src/party.rs' -/
def _root_.nunatak_stateless.party.paired
  (keys1 : keys.Keys) (session : link.Session) : Result Bool := do
  let i ← Array.index_usize session.roles 0#usize
  let b ← Array.index_usize keys1.lacks i
  if b
  then ok false
  else
    let i1 ← Array.index_usize session.roles 1#usize
    let b1 ← Array.index_usize keys1.lacks i1
    if b1
    then ok false
    else
      let i2 ← Array.index_usize session.roles 2#usize
      let b2 ← Array.index_usize keys1.lacks i2
      ok (¬ b2)

/-- [nunatak_stateless::party::{impl core::ops::drop::Drop for nunatak_stateless::party::Run}::drop]:
    Source: 'nunatak-stateless/src/party.rs' -/
def _root_.nunatak_stateless.party.Run.Insts.CoreOpsDropDrop.drop
  (self : party.Run) : Result party.Run := do
  let v ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize
      4#usize (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes))) self.xi2
  let a ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) self.salt
  let a1 ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) self.dealer_salt
  let (g, g1) := self.other_pair
  let g2 ←
    zeroize.Zeroize.Blanket.zeroize
      nunatak.field.Gf256.Insts.ZeroizeDefaultIsZeroes g
  let g3 ←
    zeroize.Zeroize.Blanket.zeroize
      nunatak.field.Gf256.Insts.ZeroizeDefaultIsZeroes g1
  let a2 ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) self.other_view
  let (g4, g5) := self.dealer_pair
  let g6 ←
    zeroize.Zeroize.Blanket.zeroize
      nunatak.field.Gf256.Insts.ZeroizeDefaultIsZeroes g4
  let g7 ←
    zeroize.Zeroize.Blanket.zeroize
      nunatak.field.Gf256.Insts.ZeroizeDefaultIsZeroes g5
  let a3 ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) self.eta_mac
  let v1 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize
      9#usize (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes))
      self.dealer_tags
  ok
    {
      self
        with
        xi2 := v,
        salt := a,
        dealer_salt := a1,
        other_pair := (g2, g3),
        other_view := a2,
        dealer_pair := (g6, g7),
        eta_mac := a3,
        dealer_tags := v1
    }

/-- [nunatak_stateless::party::{nunatak_stateless::party::Run}::start]: loop body 0:
    Source: 'nunatak-stateless/src/party.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.party.Run.start_loop0.body
  (i : Std.Usize) (a : Array Std.U8 64#usize)
  (a1 : Array (Array Std.U8 32#usize) 4#usize)
  (a2 : Array (Array Std.U8 32#usize) 4#usize) (a3 : Array Bool 4#usize)
  (a4 : Array (Array Std.U8 64#usize) 4#usize) (a5 : Array Std.U8 32#usize)
  (a6 : Array (alloc.vec.Vec Std.U32) 4#usize) (v : alloc.vec.Vec Std.U8)
  (pk : mldsa.verify.PublicKey) (v1 : alloc.vec.Vec Std.I32)
  (a7 : Array (Array (alloc.vec.Vec (Array Std.U32 9#usize)) 4#usize) 4#usize)
  (i1 : Std.U32) (mu : Array Std.U8 64#usize) (listed : alloc.vec.Vec Std.U32)
  (gs : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize)
  (nonces : alloc.vec.Vec party.NonceHeld) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    party.NonceHeld)) (alloc.vec.Vec party.NonceHeld))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done nonces)
  | some i2 =>
    let b ← alloc.vec.Vec.is_empty Global gs
    let g ←
      if b
      then ok (alloc.vec.Vec.new Std.U8)
      else
        do
        let v2 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            (alloc.vec.Vec Std.U8)) gs i2
        alloc.vec.CloneVec.clone core.clone.CloneU8 v2
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
        listed i2
    let nh ←
      party.hold_nonce
        {
          me := i,
          kd := a,
          seeds := a1,
          pair := a2,
          lacks := a3,
          names := a4,
          cookie := a5,
          pieces := a6,
          pk := v,
          «public» := pk,
          t0 := v1,
          key_tags := a7,
          rules := i1
        } mu i3 g
    let nonces1 ← alloc.vec.Vec.push nonces nh
    ok (cont (iter1, nonces1))

/-- [nunatak_stateless::party::{nunatak_stateless::party::Run}::start]: loop 0:
    Source: 'nunatak-stateless/src/party.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.party.Run.start_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (a : Array Std.U8 64#usize) (a1 : Array (Array Std.U8 32#usize) 4#usize)
  (a2 : Array (Array Std.U8 32#usize) 4#usize) (a3 : Array Bool 4#usize)
  (a4 : Array (Array Std.U8 64#usize) 4#usize) (a5 : Array Std.U8 32#usize)
  (a6 : Array (alloc.vec.Vec Std.U32) 4#usize) (v : alloc.vec.Vec Std.U8)
  (pk : mldsa.verify.PublicKey) (v1 : alloc.vec.Vec Std.I32)
  (a7 : Array (Array (alloc.vec.Vec (Array Std.U32 9#usize)) 4#usize) 4#usize)
  (i1 : Std.U32) (mu : Array Std.U8 64#usize) (listed : alloc.vec.Vec Std.U32)
  (gs : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (nonces : alloc.vec.Vec party.NonceHeld) :
  Result (alloc.vec.Vec party.NonceHeld)
  := do
  loop
    (fun (iter1, nonces1) => party.Run.start_loop0.body i a a1 a2 a3 a4 a5 a6 v
      pk v1 a7 i1 mu listed gs iter1 nonces1)
    (iter, nonces)

/-- [nunatak_stateless::party::{nunatak_stateless::party::Run}::start]: loop body 1:
    Source: 'nunatak-stateless/src/party.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.party.Run.start_loop1.body
  (i : Std.Usize) (a : Array Std.U8 64#usize)
  (a1 : Array (Array Std.U8 32#usize) 4#usize)
  (a2 : Array (Array Std.U8 32#usize) 4#usize) (a3 : Array Bool 4#usize)
  (a4 : Array (Array Std.U8 64#usize) 4#usize) (a5 : Array Std.U8 32#usize)
  (a6 : Array (alloc.vec.Vec Std.U32) 4#usize) (v : alloc.vec.Vec Std.U8)
  (pk : mldsa.verify.PublicKey) (v1 : alloc.vec.Vec Std.I32)
  (a7 : Array (Array (alloc.vec.Vec (Array Std.U32 9#usize)) 4#usize) 4#usize)
  (i1 : Std.U32) (mu : Array Std.U8 64#usize) (listed : alloc.vec.Vec Std.U32)
  (gs : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize)
  (nonces : alloc.vec.Vec party.NonceHeld) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    party.NonceHeld)) (alloc.vec.Vec party.NonceHeld))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done nonces)
  | some i2 =>
    let b ← alloc.vec.Vec.is_empty Global gs
    let g ←
      if b
      then ok (alloc.vec.Vec.new Std.U8)
      else
        do
        let v2 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            (alloc.vec.Vec Std.U8)) gs i2
        alloc.vec.CloneVec.clone core.clone.CloneU8 v2
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
        listed i2
    let nh ←
      party.hold_nonce
        {
          me := i,
          kd := a,
          seeds := a1,
          pair := a2,
          lacks := a3,
          names := a4,
          cookie := a5,
          pieces := a6,
          pk := v,
          «public» := pk,
          t0 := v1,
          key_tags := a7,
          rules := i1
        } mu i3 g
    let nonces1 ← alloc.vec.Vec.push nonces nh
    ok (cont (iter1, nonces1))

/-- [nunatak_stateless::party::{nunatak_stateless::party::Run}::start]: loop 1:
    Source: 'nunatak-stateless/src/party.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.party.Run.start_loop1
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (a : Array Std.U8 64#usize) (a1 : Array (Array Std.U8 32#usize) 4#usize)
  (a2 : Array (Array Std.U8 32#usize) 4#usize) (a3 : Array Bool 4#usize)
  (a4 : Array (Array Std.U8 64#usize) 4#usize) (a5 : Array Std.U8 32#usize)
  (a6 : Array (alloc.vec.Vec Std.U32) 4#usize) (v : alloc.vec.Vec Std.U8)
  (pk : mldsa.verify.PublicKey) (v1 : alloc.vec.Vec Std.I32)
  (a7 : Array (Array (alloc.vec.Vec (Array Std.U32 9#usize)) 4#usize) 4#usize)
  (i1 : Std.U32) (mu : Array Std.U8 64#usize) (listed : alloc.vec.Vec Std.U32)
  (gs : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (nonces : alloc.vec.Vec party.NonceHeld) :
  Result (alloc.vec.Vec party.NonceHeld)
  := do
  loop
    (fun (iter1, nonces1) => party.Run.start_loop1.body i a a1 a2 a3 a4 a5 a6 v
      pk v1 a7 i1 mu listed gs iter1 nonces1)
    (iter, nonces)

/-- [nunatak_stateless::party::{nunatak_stateless::party::Run}::start]: loop body 2:
    Source: 'nunatak-stateless/src/party.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.party.Run.start_loop2.body
  (i : Std.Usize) (a : Array Std.U8 64#usize)
  (a1 : Array (Array Std.U8 32#usize) 4#usize)
  (a2 : Array (Array Std.U8 32#usize) 4#usize) (a3 : Array Bool 4#usize)
  (a4 : Array (Array Std.U8 64#usize) 4#usize) (a5 : Array Std.U8 32#usize)
  (a6 : Array (alloc.vec.Vec Std.U32) 4#usize) (v : alloc.vec.Vec Std.U8)
  (pk : mldsa.verify.PublicKey) (v1 : alloc.vec.Vec Std.I32)
  (a7 : Array (Array (alloc.vec.Vec (Array Std.U32 9#usize)) 4#usize) 4#usize)
  (i1 : Std.U32) (mu : Array Std.U8 64#usize) (listed : alloc.vec.Vec Std.U32)
  (gs : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize)
  (nonces : alloc.vec.Vec party.NonceHeld) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    party.NonceHeld)) (alloc.vec.Vec party.NonceHeld))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done nonces)
  | some i2 =>
    let b ← alloc.vec.Vec.is_empty Global gs
    let g ←
      if b
      then ok (alloc.vec.Vec.new Std.U8)
      else
        do
        let v2 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            (alloc.vec.Vec Std.U8)) gs i2
        alloc.vec.CloneVec.clone core.clone.CloneU8 v2
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
        listed i2
    let nh ←
      party.hold_nonce
        {
          me := i,
          kd := a,
          seeds := a1,
          pair := a2,
          lacks := a3,
          names := a4,
          cookie := a5,
          pieces := a6,
          pk := v,
          «public» := pk,
          t0 := v1,
          key_tags := a7,
          rules := i1
        } mu i3 g
    let nonces1 ← alloc.vec.Vec.push nonces nh
    ok (cont (iter1, nonces1))

/-- [nunatak_stateless::party::{nunatak_stateless::party::Run}::start]: loop 2:
    Source: 'nunatak-stateless/src/party.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.party.Run.start_loop2
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (a : Array Std.U8 64#usize) (a1 : Array (Array Std.U8 32#usize) 4#usize)
  (a2 : Array (Array Std.U8 32#usize) 4#usize) (a3 : Array Bool 4#usize)
  (a4 : Array (Array Std.U8 64#usize) 4#usize) (a5 : Array Std.U8 32#usize)
  (a6 : Array (alloc.vec.Vec Std.U32) 4#usize) (v : alloc.vec.Vec Std.U8)
  (pk : mldsa.verify.PublicKey) (v1 : alloc.vec.Vec Std.I32)
  (a7 : Array (Array (alloc.vec.Vec (Array Std.U32 9#usize)) 4#usize) 4#usize)
  (i1 : Std.U32) (mu : Array Std.U8 64#usize) (listed : alloc.vec.Vec Std.U32)
  (gs : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (nonces : alloc.vec.Vec party.NonceHeld) :
  Result (alloc.vec.Vec party.NonceHeld)
  := do
  loop
    (fun (iter1, nonces1) => party.Run.start_loop2.body i a a1 a2 a3 a4 a5 a6 v
      pk v1 a7 i1 mu listed gs iter1 nonces1)
    (iter, nonces)

/-- [nunatak_stateless::party::{nunatak_stateless::party::Run}::start]:
    Source: 'nunatak-stateless/src/party.rs' -/
def _root_.nunatak_stateless.party.Run.start
  (keys1 : keys.Keys) (session : link.Session) (given : Slice link.Given) :
  Result (core.result.Result (party.Run × link.Reply) Abort)
  := do
  let b ← link.Session.valid session
  if b
  then
    let o ← link.Session.role_of session keys1.me
    let r ← core.option.Option.ok_or o Abort.Order
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let o1 ← link.Session.adder_plan session
      let r1 ← core.option.Option.ok_or o1 Abort.Order
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let b1 ← party.paired keys1 session
        if b1
        then
          let b2 ← party.tagged keys1 session val
          if b2
          then
            let a ← keys.Keys.tr keys1
            let s := alloc.vec.Vec.deref session.message
            let mu ← sign.mu a s
            let first_view ← link.Session.first_view session keys1.kd mu
            let listed ← link.Session.nonces session
            let i := alloc.vec.Vec.len listed
            let gs := alloc.vec.Vec.with_capacity (alloc.vec.Vec Std.U8) i
            let b3 ←
              link.Kind.Insts.CoreCmpPartialEqKind.eq session.kind
                link.Kind.Attempts
            if b3
            then
              let b4 ←
                core.cmp.PartialEq.ne.trait_default
                  adder.Role.Insts.CoreCmpPartialEqRole val adder.Role.Dealer
              if b4
              then
                let r2 ← party.needed_facts keys1 session mu given
                let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
                match cf2 with
                | core.ops.control_flow.ControlFlow.Continue val2 =>
                  let b5 ←
                    link.Kind.Insts.CoreCmpPartialEqKind.eq session.kind
                      link.Kind.Nonces
                  let per ←
                    if b5
                    then ok params.NONCE_LEN
                    else ok params.COMMIT_LEN
                  let i1 := alloc.vec.Vec.len session.items
                  let i2 ← i1 * per
                  let words ← i2 / 64#usize
                  let i3 := alloc.vec.Vec.len listed
                  let nonces := alloc.vec.Vec.with_capacity party.NonceHeld i3
                  let i4 := alloc.vec.Vec.len listed
                  let nonces1 ←
                    party.Run.start_loop0 { start := 0#usize, «end» := i4 }
                      keys1.me keys1.kd keys1.seeds keys1.pair keys1.lacks
                      keys1.names keys1.cookie keys1.pieces keys1.pk
                      keys1.public keys1.t0 keys1.key_tags keys1.rules mu
                      listed val2 nonces
                  let b6 ←
                    adder.Role.Insts.CoreCmpPartialEqRole.eq val
                      adder.Role.Dealer
                  let salt ←
                    if b6
                    then ok (Array.repeat 32#usize 0#u8)
                    else
                      do
                      let b7 ←
                        adder.Role.Insts.CoreCmpPartialEqRole.eq val
                          adder.Role.First
                      let other ←
                        if b7
                        then Array.index_usize session.roles 2#usize
                        else Array.index_usize session.roles 1#usize
                      let a1 ← Array.index_usize keys1.pair other
                      let s1 ←
                        lift (Array.to_slice
                          (Array.make 10#usize [
                            112#u8, 114#u8, 111#u8, 111#u8, 102#u8, 45#u8,
                            115#u8, 97#u8, 108#u8, 116#u8
                            ]))
                      let s2 ← lift (Array.to_slice first_view)
                      oracle.derive a1 s1 s2
                  let b7 ←
                    adder.Role.Insts.CoreCmpPartialEqRole.eq val
                      adder.Role.First
                  let dealer_salt ←
                    if b7
                    then ok (Array.repeat 32#usize 0#u8)
                    else
                      do
                      let i5 ← Array.index_usize session.roles 1#usize
                      let a1 ← Array.index_usize keys1.seeds i5
                      let s1 ←
                        lift (Array.to_slice
                          (Array.make 10#usize [
                            112#u8, 114#u8, 111#u8, 111#u8, 102#u8, 45#u8,
                            115#u8, 97#u8, 108#u8, 116#u8
                            ]))
                      let s2 ← lift (Array.to_slice first_view)
                      oracle.derive a1 s1 s2
                  let a1 := Array.repeat 32#usize 0#u8
                  let a2 := Array.repeat 32#usize 0#u8
                  let a3 ←
                    adder.Adder.new val1 val words a1 a2 (alloc.vec.Vec.new
                      (alloc.vec.Vec Std.U64)) (alloc.vec.Vec.new
                      (alloc.vec.Vec Std.U64)) (alloc.vec.Vec.new
                      (alloc.vec.Vec Std.U64))
                  let p ← adder.plan_of val1
                  let i5 ← adder.Plan.exchanges p
                  let a4 := Array.repeat 64#usize 0#u8
                  let a5 := Array.repeat 4#usize 0#u64
                  let a6 := Array.repeat 4#usize 0#u64
                  let a7 := Array.repeat 64#usize 0#u8
                  let a8 := Array.repeat 4#usize 0#u64
                  let a9 := Array.repeat 4#usize 0#u64
                  let a10 := Array.repeat 32#usize 0#u8
                  let (a11, run) ←
                    party.Run.make_adder
                      {
                        session,
                        role := val,
                        me := keys1.me,
                        parties := session.roles,
                        mu,
                        view := first_view,
                        round := 0#usize,
                        exchanges := i5,
                        words,
                        adder := a3,
                        sent := (Array.make 3#usize [ none, none, none ]),
                        done := false,
                        nonces := nonces1,
                        xi2 :=
                          (alloc.vec.Vec.new
                            (Array
                            (alloc.vec.Vec
                            Std.U32)
                            4#usize)),
                        top_view := a4,
                        salt,
                        dealer_salt,
                        other_pair := (a5, a6),
                        other_coins := (alloc.vec.Vec.new Std.U8),
                        other_view := a7,
                        dealer_pair := (a8, a9),
                        dealer_coins := (alloc.vec.Vec.new Std.U8),
                        eta_mac := a10,
                        dealer_tags :=
                          (alloc.vec.Vec.new (Array Std.U32 9#usize)),
                        attempts := (alloc.vec.Vec.new party.Attempt),
                        passes := (alloc.vec.Vec.new (Option Std.Usize)),
                        report := (alloc.vec.Vec.new link.Fact),
                        reported_until := 0#usize,
                        signature := none
                      } keys1 val1
                  let due := Array.repeat 3#usize false
                  let b8 ←
                    adder.Role.Insts.CoreCmpPartialEqRole.eq val
                      adder.Role.Dealer
                  let (a12, out, due1) ←
                    if b8
                    then
                      do
                      let a13 ← adder.Adder.deal_round a11 first_view
                      let (v, a14) ← adder.Adder.dealt a13
                      let v1 ← party.plane_bytes v 0#usize
                      massert (2#usize < 3#usize)
                      let (v2, index_mut_back) ←
                        Array.index_mut_usize
                          (Array.make 3#usize [
                            alloc.vec.Vec.new Std.U8, alloc.vec.Vec.new Std.U8,
                            alloc.vec.Vec.new Std.U8
                            ]) 2#usize
                      let out1 := index_mut_back v2
                      let a15 ← Array.update out1 2#usize v1
                      let a16 ← Array.update due 2#usize true
                      ok (a14, a15, a16)
                    else
                      ok (a11,
                        (Array.make 3#usize [
                           alloc.vec.Vec.new Std.U8, alloc.vec.Vec.new Std.U8,
                           alloc.vec.Vec.new Std.U8
                           ] : Array (alloc.vec.Vec Std.U8) 3#usize), due)
                  let (reply, run1) ←
                    party.Run.encrypt_reply { run with adder := a12 } keys1 out
                      due1
                  ok (core.result.Result.Ok (run1, reply))
                | core.ops.control_flow.ControlFlow.Break residual =>
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                    (party.Run × link.Reply) (core.convert.FromSame Abort)
                    residual
              else
                let b5 ←
                  link.Kind.Insts.CoreCmpPartialEqKind.eq session.kind
                    link.Kind.Nonces
                let per ←
                  if b5
                  then ok params.NONCE_LEN
                  else ok params.COMMIT_LEN
                let i1 := alloc.vec.Vec.len session.items
                let i2 ← i1 * per
                let words ← i2 / 64#usize
                let i3 := alloc.vec.Vec.len listed
                let nonces := alloc.vec.Vec.with_capacity party.NonceHeld i3
                let i4 := alloc.vec.Vec.len listed
                let nonces1 ←
                  party.Run.start_loop1 { start := 0#usize, «end» := i4 }
                    keys1.me keys1.kd keys1.seeds keys1.pair keys1.lacks
                    keys1.names keys1.cookie keys1.pieces keys1.pk keys1.public
                    keys1.t0 keys1.key_tags keys1.rules mu listed gs nonces
                let b6 ←
                  adder.Role.Insts.CoreCmpPartialEqRole.eq val
                    adder.Role.Dealer
                let salt ←
                  if b6
                  then ok (Array.repeat 32#usize 0#u8)
                  else
                    do
                    let b7 ←
                      adder.Role.Insts.CoreCmpPartialEqRole.eq val
                        adder.Role.First
                    let other ←
                      if b7
                      then Array.index_usize session.roles 2#usize
                      else Array.index_usize session.roles 1#usize
                    let a1 ← Array.index_usize keys1.pair other
                    let s1 ←
                      lift (Array.to_slice
                        (Array.make 10#usize [
                          112#u8, 114#u8, 111#u8, 111#u8, 102#u8, 45#u8,
                          115#u8, 97#u8, 108#u8, 116#u8
                          ]))
                    let s2 ← lift (Array.to_slice first_view)
                    oracle.derive a1 s1 s2
                let b7 ←
                  adder.Role.Insts.CoreCmpPartialEqRole.eq val adder.Role.First
                let dealer_salt ←
                  if b7
                  then ok (Array.repeat 32#usize 0#u8)
                  else
                    do
                    let i5 ← Array.index_usize session.roles 1#usize
                    let a1 ← Array.index_usize keys1.seeds i5
                    let s1 ←
                      lift (Array.to_slice
                        (Array.make 10#usize [
                          112#u8, 114#u8, 111#u8, 111#u8, 102#u8, 45#u8,
                          115#u8, 97#u8, 108#u8, 116#u8
                          ]))
                    let s2 ← lift (Array.to_slice first_view)
                    oracle.derive a1 s1 s2
                let a1 := Array.repeat 32#usize 0#u8
                let a2 := Array.repeat 32#usize 0#u8
                let a3 ←
                  adder.Adder.new val1 val words a1 a2 (alloc.vec.Vec.new
                    (alloc.vec.Vec Std.U64)) (alloc.vec.Vec.new (alloc.vec.Vec
                    Std.U64)) (alloc.vec.Vec.new (alloc.vec.Vec Std.U64))
                let p ← adder.plan_of val1
                let i5 ← adder.Plan.exchanges p
                let a4 := Array.repeat 64#usize 0#u8
                let a5 := Array.repeat 4#usize 0#u64
                let a6 := Array.repeat 4#usize 0#u64
                let a7 := Array.repeat 64#usize 0#u8
                let a8 := Array.repeat 4#usize 0#u64
                let a9 := Array.repeat 4#usize 0#u64
                let a10 := Array.repeat 32#usize 0#u8
                let (a11, run) ←
                  party.Run.make_adder
                    {
                      session,
                      role := val,
                      me := keys1.me,
                      parties := session.roles,
                      mu,
                      view := first_view,
                      round := 0#usize,
                      exchanges := i5,
                      words,
                      adder := a3,
                      sent := (Array.make 3#usize [ none, none, none ]),
                      done := false,
                      nonces := nonces1,
                      xi2 :=
                        (alloc.vec.Vec.new
                          (Array
                          (alloc.vec.Vec
                          Std.U32)
                          4#usize)),
                      top_view := a4,
                      salt,
                      dealer_salt,
                      other_pair := (a5, a6),
                      other_coins := (alloc.vec.Vec.new Std.U8),
                      other_view := a7,
                      dealer_pair := (a8, a9),
                      dealer_coins := (alloc.vec.Vec.new Std.U8),
                      eta_mac := a10,
                      dealer_tags :=
                        (alloc.vec.Vec.new (Array Std.U32 9#usize)),
                      attempts := (alloc.vec.Vec.new party.Attempt),
                      passes := (alloc.vec.Vec.new (Option Std.Usize)),
                      report := (alloc.vec.Vec.new link.Fact),
                      reported_until := 0#usize,
                      signature := none
                    } keys1 val1
                let due := Array.repeat 3#usize false
                let b8 ←
                  adder.Role.Insts.CoreCmpPartialEqRole.eq val
                    adder.Role.Dealer
                let (a12, out, due1) ←
                  if b8
                  then
                    do
                    let a13 ← adder.Adder.deal_round a11 first_view
                    let (v, a14) ← adder.Adder.dealt a13
                    let v1 ← party.plane_bytes v 0#usize
                    massert (2#usize < 3#usize)
                    let (v2, index_mut_back) ←
                      Array.index_mut_usize
                        (Array.make 3#usize [
                          alloc.vec.Vec.new Std.U8, alloc.vec.Vec.new Std.U8,
                          alloc.vec.Vec.new Std.U8
                          ]) 2#usize
                    let out1 := index_mut_back v2
                    let a15 ← Array.update out1 2#usize v1
                    let a16 ← Array.update due 2#usize true
                    ok (a14, a15, a16)
                  else
                    ok (a11,
                      (Array.make 3#usize [
                         alloc.vec.Vec.new Std.U8, alloc.vec.Vec.new Std.U8,
                         alloc.vec.Vec.new Std.U8
                         ] : Array (alloc.vec.Vec Std.U8) 3#usize), due)
                let (reply, run1) ←
                  party.Run.encrypt_reply { run with adder := a12 } keys1 out
                    due1
                ok (core.result.Result.Ok (run1, reply))
            else
              let b4 ←
                link.Kind.Insts.CoreCmpPartialEqKind.eq session.kind
                  link.Kind.Nonces
              let per ←
                if b4
                then ok params.NONCE_LEN
                else ok params.COMMIT_LEN
              let i1 := alloc.vec.Vec.len session.items
              let i2 ← i1 * per
              let words ← i2 / 64#usize
              let i3 := alloc.vec.Vec.len listed
              let nonces := alloc.vec.Vec.with_capacity party.NonceHeld i3
              let i4 := alloc.vec.Vec.len listed
              let nonces1 ←
                party.Run.start_loop2 { start := 0#usize, «end» := i4 }
                  keys1.me keys1.kd keys1.seeds keys1.pair keys1.lacks
                  keys1.names keys1.cookie keys1.pieces keys1.pk keys1.public
                  keys1.t0 keys1.key_tags keys1.rules mu listed gs nonces
              let b5 ←
                adder.Role.Insts.CoreCmpPartialEqRole.eq val adder.Role.Dealer
              let salt ←
                if b5
                then ok (Array.repeat 32#usize 0#u8)
                else
                  do
                  let b6 ←
                    adder.Role.Insts.CoreCmpPartialEqRole.eq val
                      adder.Role.First
                  let other ←
                    if b6
                    then Array.index_usize session.roles 2#usize
                    else Array.index_usize session.roles 1#usize
                  let a1 ← Array.index_usize keys1.pair other
                  let s1 ←
                    lift (Array.to_slice
                      (Array.make 10#usize [
                        112#u8, 114#u8, 111#u8, 111#u8, 102#u8, 45#u8, 115#u8,
                        97#u8, 108#u8, 116#u8
                        ]))
                  let s2 ← lift (Array.to_slice first_view)
                  oracle.derive a1 s1 s2
              let b6 ←
                adder.Role.Insts.CoreCmpPartialEqRole.eq val adder.Role.First
              let dealer_salt ←
                if b6
                then ok (Array.repeat 32#usize 0#u8)
                else
                  do
                  let i5 ← Array.index_usize session.roles 1#usize
                  let a1 ← Array.index_usize keys1.seeds i5
                  let s1 ←
                    lift (Array.to_slice
                      (Array.make 10#usize [
                        112#u8, 114#u8, 111#u8, 111#u8, 102#u8, 45#u8, 115#u8,
                        97#u8, 108#u8, 116#u8
                        ]))
                  let s2 ← lift (Array.to_slice first_view)
                  oracle.derive a1 s1 s2
              let a1 := Array.repeat 32#usize 0#u8
              let a2 := Array.repeat 32#usize 0#u8
              let a3 ←
                adder.Adder.new val1 val words a1 a2 (alloc.vec.Vec.new
                  (alloc.vec.Vec Std.U64)) (alloc.vec.Vec.new (alloc.vec.Vec
                  Std.U64)) (alloc.vec.Vec.new (alloc.vec.Vec Std.U64))
              let p ← adder.plan_of val1
              let i5 ← adder.Plan.exchanges p
              let a4 := Array.repeat 64#usize 0#u8
              let a5 := Array.repeat 4#usize 0#u64
              let a6 := Array.repeat 4#usize 0#u64
              let a7 := Array.repeat 64#usize 0#u8
              let a8 := Array.repeat 4#usize 0#u64
              let a9 := Array.repeat 4#usize 0#u64
              let a10 := Array.repeat 32#usize 0#u8
              let (a11, run) ←
                party.Run.make_adder
                  {
                    session,
                    role := val,
                    me := keys1.me,
                    parties := session.roles,
                    mu,
                    view := first_view,
                    round := 0#usize,
                    exchanges := i5,
                    words,
                    adder := a3,
                    sent := (Array.make 3#usize [ none, none, none ]),
                    done := false,
                    nonces := nonces1,
                    xi2 :=
                      (alloc.vec.Vec.new
                        (Array
                        (alloc.vec.Vec
                        Std.U32)
                        4#usize)),
                    top_view := a4,
                    salt,
                    dealer_salt,
                    other_pair := (a5, a6),
                    other_coins := (alloc.vec.Vec.new Std.U8),
                    other_view := a7,
                    dealer_pair := (a8, a9),
                    dealer_coins := (alloc.vec.Vec.new Std.U8),
                    eta_mac := a10,
                    dealer_tags := (alloc.vec.Vec.new (Array Std.U32 9#usize)),
                    attempts := (alloc.vec.Vec.new party.Attempt),
                    passes := (alloc.vec.Vec.new (Option Std.Usize)),
                    report := (alloc.vec.Vec.new link.Fact),
                    reported_until := 0#usize,
                    signature := none
                  } keys1 val1
              let due := Array.repeat 3#usize false
              let b7 ←
                adder.Role.Insts.CoreCmpPartialEqRole.eq val adder.Role.Dealer
              let (a12, out, due1) ←
                if b7
                then
                  do
                  let a13 ← adder.Adder.deal_round a11 first_view
                  let (v, a14) ← adder.Adder.dealt a13
                  let v1 ← party.plane_bytes v 0#usize
                  massert (2#usize < 3#usize)
                  let (v2, index_mut_back) ←
                    Array.index_mut_usize
                      (Array.make 3#usize [
                        alloc.vec.Vec.new Std.U8, alloc.vec.Vec.new Std.U8,
                        alloc.vec.Vec.new Std.U8
                        ]) 2#usize
                  let out1 := index_mut_back v2
                  let a15 ← Array.update out1 2#usize v1
                  let a16 ← Array.update due 2#usize true
                  ok (a14, a15, a16)
                else
                  ok (a11,
                    (Array.make 3#usize [
                       alloc.vec.Vec.new Std.U8, alloc.vec.Vec.new Std.U8,
                       alloc.vec.Vec.new Std.U8
                       ] : Array (alloc.vec.Vec Std.U8) 3#usize), due)
              let (reply, run1) ←
                party.Run.encrypt_reply { run with adder := a12 } keys1 out
                  due1
              ok (core.result.Result.Ok (run1, reply))
          else ok (core.result.Result.Err Abort.Key)
        else ok (core.result.Result.Err Abort.Key)
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (party.Run × link.Reply) (core.convert.FromSame Abort) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (party.Run × link.Reply) (core.convert.FromSame Abort) residual
  else ok (core.result.Result.Err Abort.Order)

/-- [nunatak_stateless::party::{nunatak_stateless::party::Run}::step_into]:
    Source: 'nunatak-stateless/src/party.rs' -/
def _root_.nunatak_stateless.party.Run.step_into
  (self : party.Run) (keys1 : keys.Keys) (d : link.Delivery)
  (reply : link.Reply) :
  Result ((core.result.Result Unit Abort) × party.Run × link.Reply)
  := do
  let (r, self1) ← party.Run.step self keys1 d
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    ok (core.result.Result.Ok (), self1, val)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame Abort) residual
    ok (r1, self1, reply)

/-- [nunatak_stateless::party::replay]: loop body 0:
    Source: 'nunatak-stateless/src/party.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.party.replay_loop.body
  (keys1 : keys.Keys) (deliveries : Slice link.Delivery)
  (iter : core.ops.range.Range Std.Usize) (run : party.Run)
  (reply : link.Reply) (ok1 : Bool) (why : Abort) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × party.Run ×
    link.Reply × Bool × Abort) (party.Run × link.Reply × Bool × Abort))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (run, reply, ok1, why))
  | some i =>
    if ok1
    then
      let d ← Slice.index_usize deliveries i
      let (step, run1, reply1) ← party.Run.step_into run keys1 d reply
      match step with
      | core.result.Result.Ok _ => ok (cont (iter1, run1, reply1, true, why))
      | core.result.Result.Err e => ok (cont (iter1, run1, reply1, false, e))
    else ok (cont (iter1, run, reply, false, why))

/-- [nunatak_stateless::party::replay]: loop 0:
    Source: 'nunatak-stateless/src/party.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.party.replay_loop
  (iter : core.ops.range.Range Std.Usize) (run : party.Run) (keys1 : keys.Keys)
  (deliveries : Slice link.Delivery) (reply : link.Reply) (ok1 : Bool)
  (why : Abort) :
  Result (party.Run × link.Reply × Bool × Abort)
  := do
  loop
    (fun (iter1, run1, reply1, ok2, why1) => party.replay_loop.body keys1
      deliveries iter1 run1 reply1 ok2 why1)
    (iter, run, reply, ok1, why)

/-- [nunatak_stateless::party::replay]:
    Source: 'nunatak-stateless/src/party.rs' -/
def _root_.nunatak_stateless.party.replay
  (run : party.Run) (keys1 : keys.Keys) (deliveries : Slice link.Delivery)
  (first : link.Reply) :
  Result (core.result.Result (party.Run × link.Reply) Abort)
  := do
  let i := Slice.len deliveries
  let (run1, reply, ok1, why) ←
    party.replay_loop { start := 0#usize, «end» := i } run keys1 deliveries
      first true Abort.Order
  if ok1
  then ok (core.result.Result.Ok (run1, reply))
  else ok (core.result.Result.Err why)

/-- [nunatak_stateless::party::{nunatak_stateless::party::Party}::follows]:
    Source: 'nunatak-stateless/src/party.rs' -/
def _root_.nunatak_stateless.party.Party.follows
  (self : party.Party) (v : Array Std.U8 64#usize) (delivery : link.Delivery) :
  Result Bool
  := do
  match self.cache with
  | none => ok false
  | some run =>
    let a ← link.next_view run.view delivery.slots
    let b ← core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a v
    if b
    then ok (¬ run.done)
    else ok false

/-- [nunatak_stateless::party::{nunatak_stateless::party::Party}::handle_true]:
    Source: 'nunatak-stateless/src/party.rs' -/
def _root_.nunatak_stateless.party.Party.handle_true
  (self : party.Party) (req : link.Request) :
  Result ((core.result.Result link.Reply Abort) × party.Party)
  := do
  match req with
  | link.Request.Start session given =>
    let s := alloc.vec.Vec.deref given
    let r ← party.Run.start self.keys session s
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let (run, reply) := val
      ok (core.result.Result.Ok reply, { self with cache := (some run) })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          link.Reply (core.convert.FromSame Abort) residual
      ok (r1, self)
  | link.Request.Next v delivery =>
    let b ← party.Party.follows self v delivery
    if b
    then
      let (o, o1) := core.option.Option.take self.cache
      let r ← core.option.Option.ok_or o Abort.Cache
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let (r1, run) ← party.Run.step val self.keys delivery
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue val1 =>
          ok (core.result.Result.Ok val1, { self with cache := (some run) })
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r2 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              link.Reply (core.convert.FromSame Abort) residual
          ok (r2, { self with cache := o1 })
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r1 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            link.Reply (core.convert.FromSame Abort) residual
        ok (r1, { self with cache := o1 })
    else ok (core.result.Result.Err Abort.Cache, self)
  | link.Request.Replay session given deliveries =>
    let s := alloc.vec.Vec.deref given
    let r ← party.Run.start self.keys session s
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let (run, first) := val
      let s1 := alloc.vec.Vec.deref deliveries
      let r1 ← party.replay run self.keys s1 first
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let (run1, reply) := val1
        ok (core.result.Result.Ok reply, { self with cache := (some run1) })
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            link.Reply (core.convert.FromSame Abort) residual
        ok (r2, { self with cache := none })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          link.Reply (core.convert.FromSame Abort) residual
      ok (r1, { self with cache := none })

/-- [nunatak_stateless::party::{nunatak_stateless::party::Party}::drop_finished]:
    Source: 'nunatak-stateless/src/party.rs' -/
def _root_.nunatak_stateless.party.Party.drop_finished (self : party.Party) : Result party.Party := do
  let (o, done1) ←
    match self.cache with
    | none => ok (none, false)
    | some run => ok (self.cache, run.done)
  if done1
  then ok { self with cache := none }
  else ok { self with cache := o }

/-- [nunatak_stateless::party::{nunatak_stateless::party::Party}::handle]:
    Source: 'nunatak-stateless/src/party.rs' -/
def _root_.nunatak_stateless.party.Party.handle
  (self : party.Party) (req : link.Request) :
  Result ((core.result.Result link.Reply Abort) × party.Party)
  := do
  let (r, self1) ← party.Party.handle_true self req
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let self2 ← party.Party.drop_finished self1
    ok (core.result.Result.Ok val, self2)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        link.Reply (core.convert.FromSame Abort) residual
    ok (r1, self1)

/-- [nunatak_stateless::party::{nunatak_stateless::party::Party}::answer]:
    Source: 'nunatak-stateless/src/party.rs' -/
def _root_.nunatak_stateless.party.Party.answer
  (self : party.Party) (request : Slice Std.U8) (ctx : Slice Std.U8)
  (message : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) Abort) × party.Party)
  := do
  let r ← link.Request.decode request
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let o ← link.formatted ctx message
    let r1 ← core.option.Option.ok_or o Abort.Unapproved
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let approved := alloc.vec.Vec.deref val1
      let (req, named) ←
        match val with
        | link.Request.Start s _ =>
          do
          let v ← alloc.vec.CloneVec.clone core.clone.CloneU8 s.message
          ok (val, some v)
        | link.Request.Next _ _ => ok (val, none)
        | link.Request.Replay s _ _ =>
          do
          let v ← alloc.vec.CloneVec.clone core.clone.CloneU8 s.message
          ok (val, some v)
      match named with
      | none =>
        let (o1, same) ←
          match self.cache with
          | none => ok (none, true)
          | some run =>
            do
            let same1 ←
              alloc.vec.Vec.Insts.CoreCmpPartialEqShared0Slice.eq Global
                core.cmp.PartialEqU8 run.session.message approved
            ok (self.cache, same1)
        if same
        then
          let (r2, self1) ← party.Party.handle { self with cache := o1 } req
          match r2 with
          | core.result.Result.Ok reply =>
            let a ← link.answers self1.keys.kd request
            let v ← link.Reply.encode { reply with answers := a }
            ok (core.result.Result.Ok v, self1)
          | core.result.Result.Err a =>
            match a with
            | Abort.Malformed =>
              ok (core.result.Result.Err Abort.Malformed,
                { self1 with cache := none })
            | Abort.Order =>
              ok (core.result.Result.Err Abort.Order,
                { self1 with cache := none })
            | Abort.Link =>
              ok (core.result.Result.Err Abort.Link,
                { self1 with cache := none })
            | Abort.Fact =>
              ok (core.result.Result.Err Abort.Fact,
                { self1 with cache := none })
            | Abort.Proof =>
              ok (core.result.Result.Err Abort.Proof,
                { self1 with cache := none })
            | Abort.Tag =>
              ok (core.result.Result.Err Abort.Tag,
                { self1 with cache := none })
            | Abort.Claim =>
              ok (core.result.Result.Err Abort.Claim,
                { self1 with cache := none })
            | Abort.Verify =>
              ok (core.result.Result.Err Abort.Verify,
                { self1 with cache := none })
            | Abort.Cache => ok (core.result.Result.Err Abort.Cache, self1)
            | Abort.Key =>
              ok (core.result.Result.Err Abort.Key,
                { self1 with cache := none })
            | Abort.Unapproved =>
              ok (core.result.Result.Err Abort.Unapproved,
                { self1 with cache := none })
        else ok (core.result.Result.Err Abort.Cache, { self with cache := o1 })
      | some m =>
        let approved_it ←
          alloc.vec.Vec.Insts.CoreCmpPartialEqShared0Slice.eq Global
            core.cmp.PartialEqU8 m approved
        if approved_it
        then
          let (r2, self1) ← party.Party.handle self req
          match r2 with
          | core.result.Result.Ok reply =>
            let a ← link.answers self1.keys.kd request
            let v ← link.Reply.encode { reply with answers := a }
            ok (core.result.Result.Ok v, self1)
          | core.result.Result.Err a =>
            match a with
            | Abort.Malformed =>
              ok (core.result.Result.Err Abort.Malformed,
                { self1 with cache := none })
            | Abort.Order =>
              ok (core.result.Result.Err Abort.Order,
                { self1 with cache := none })
            | Abort.Link =>
              ok (core.result.Result.Err Abort.Link,
                { self1 with cache := none })
            | Abort.Fact =>
              ok (core.result.Result.Err Abort.Fact,
                { self1 with cache := none })
            | Abort.Proof =>
              ok (core.result.Result.Err Abort.Proof,
                { self1 with cache := none })
            | Abort.Tag =>
              ok (core.result.Result.Err Abort.Tag,
                { self1 with cache := none })
            | Abort.Claim =>
              ok (core.result.Result.Err Abort.Claim,
                { self1 with cache := none })
            | Abort.Verify =>
              ok (core.result.Result.Err Abort.Verify,
                { self1 with cache := none })
            | Abort.Cache => ok (core.result.Result.Err Abort.Cache, self1)
            | Abort.Key =>
              ok (core.result.Result.Err Abort.Key,
                { self1 with cache := none })
            | Abort.Unapproved =>
              ok (core.result.Result.Err Abort.Unapproved,
                { self1 with cache := none })
        else ok (core.result.Result.Err Abort.Unapproved, self)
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

/-- [nunatak_stateless::party::{nunatak_stateless::party::Party}::answer_named]:
    Source: 'nunatak-stateless/src/party.rs' -/
def _root_.nunatak_stateless.party.Party.answer_named
  (self : party.Party) (request : Slice Std.U8) (ctx : Slice Std.U8)
  (message : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) link.Stop) × party.Party)
  := do
  let (r, self1) ← party.Party.answer self request ctx message
  match r with
  | core.result.Result.Ok reply => ok (core.result.Result.Ok reply, self1)
  | core.result.Result.Err reason =>
    let a ← link.answers self1.keys.kd request
    ok (core.result.Result.Err { reason, answers := a }, self1)

/-- Trait implementation: [nunatak_stateless::party::{impl core::ops::drop::Drop for nunatak_stateless::party::Attempt}]
    Source: 'nunatak-stateless/src/party.rs' -/
@[reducible]
def _root_.nunatak_stateless.party.Attempt.Insts.CoreOpsDropDrop : core.ops.drop.Drop party.Attempt := {
  drop := party.Attempt.Insts.CoreOpsDropDrop.drop
}

/-- Trait implementation: [nunatak_stateless::party::{impl core::ops::drop::Drop for nunatak_stateless::party::NonceHeld}]
    Source: 'nunatak-stateless/src/party.rs' -/
@[reducible]
def _root_.nunatak_stateless.party.NonceHeld.Insts.CoreOpsDropDrop : core.ops.drop.Drop party.NonceHeld
  := {
  drop := party.NonceHeld.Insts.CoreOpsDropDrop.drop
}

/-- Trait implementation: [nunatak_stateless::party::{impl core::ops::drop::Drop for nunatak_stateless::party::Run}]
    Source: 'nunatak-stateless/src/party.rs' -/
@[reducible]
def _root_.nunatak_stateless.party.Run.Insts.CoreOpsDropDrop : core.ops.drop.Drop party.Run := {
  drop := party.Run.Insts.CoreOpsDropDrop.drop
}

end nunatak_stateless
