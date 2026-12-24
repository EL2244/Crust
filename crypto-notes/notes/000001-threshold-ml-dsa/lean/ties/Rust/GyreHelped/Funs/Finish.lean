-- Written by code/translate.sh from the crate gyre-helped. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GyreHelped.Types
import Rust.GyreHelped.Ext
import Rust.GyreHelped.Funs.Extension
import Rust.GyreHelped.Funs.Key
import Rust.GyreHelped.Funs.PublicTest
import Rust.GyreHelped.Funs.Sign
import Rust.GyreHelped.Funs.Wire
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace gyre_helped

variable [X : Ext]

/-- [gyre_helped::finish::MASK_OFFSET]
    Source: 'gyre-helped/src/finish.rs' -/
@[global_simps, irreducible]
def _root_.gyre_helped.finish.MASK_OFFSET : Result Std.U32 := do
  let i ← 1024#u32 * 292#u32
  292#u32 + i

/-- [gyre_helped::finish::unpack_mask]: loop body 0:
    Source: 'gyre-helped/src/finish.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.finish.unpack_mask_loop.body
  (packed : Slice Std.U32) (iter : core.ops.range.Range Std.Usize)
  (m : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done m)
  | some g =>
    let i ← Slice.index_usize packed g
    let i1 ← finish.MASK_OFFSET
    let u ← mldsa.ring.add i i1
    let i2 ← u % 1024#u32
    let i3 ← mldsa.ring.sub i2 292#u32
    let m1 ← alloc.vec.Vec.push m i3
    let i4 ← u / 1024#u32
    let i5 ← mldsa.ring.sub i4 292#u32
    let m2 ← alloc.vec.Vec.push m1 i5
    ok (cont (iter1, m2))

/-- [gyre_helped::finish::unpack_mask]: loop 0:
    Source: 'gyre-helped/src/finish.rs' -/
@[rust_loop]
def _root_.gyre_helped.finish.unpack_mask_loop
  (iter : core.ops.range.Range Std.Usize) (packed : Slice Std.U32)
  (m : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, m1) => finish.unpack_mask_loop.body packed iter1 m1)
    (iter, m)

/-- [gyre_helped::finish::unpack_mask]:
    Source: 'gyre-helped/src/finish.rs' -/
def _root_.gyre_helped.finish.unpack_mask
  (packed : Slice Std.U32) : Result (alloc.vec.Vec Std.U32) := do
  let m := alloc.vec.Vec.with_capacity Std.U32 key.N1
  let i := Slice.len packed
  finish.unpack_mask_loop { start := 0#usize, «end» := i } packed m

/-- [gyre_helped::finish::read_all]: loop body 0:
    Source: 'gyre-helped/src/finish.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.finish.read_all_loop.body
  (replies : Slice (alloc.vec.Vec Std.U8)) (n : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U32)) (ok1 : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U32)) × Bool) ((alloc.vec.Vec (alloc.vec.Vec Std.U32)) ×
    Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, ok1))
  | some q =>
    let v ← Slice.index_usize replies q
    let s := alloc.vec.Vec.deref v
    let r ← wire.Reader.new s
    let (r1, r2) ← wire.Reader.values r n
    match r1 with
    | core.result.Result.Ok v1 =>
      let r3 ← wire.Reader.end r2
      let b ← core.result.Result.is_err r3
      let ok2 ← if b
                then ok false
                else ok ok1
      let out1 ← alloc.vec.Vec.push out v1
      ok (cont (iter1, out1, ok2))
    | core.result.Result.Err _ => ok (cont (iter1, out, false))

/-- [gyre_helped::finish::read_all]: loop 0:
    Source: 'gyre-helped/src/finish.rs' -/
@[rust_loop]
def _root_.gyre_helped.finish.read_all_loop
  (iter : core.ops.range.Range Std.Usize)
  (replies : Slice (alloc.vec.Vec Std.U8)) (n : Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U32)) (ok1 : Bool) :
  Result ((alloc.vec.Vec (alloc.vec.Vec Std.U32)) × Bool)
  := do
  loop
    (fun (iter1, out1, ok2) => finish.read_all_loop.body replies n iter1 out1
      ok2)
    (iter, out, ok1)

/-- [gyre_helped::finish::read_all]:
    Source: 'gyre-helped/src/finish.rs' -/
def _root_.gyre_helped.finish.read_all
  (replies : Slice (alloc.vec.Vec Std.U8)) (n : Std.Usize) :
  Result (core.result.Result (alloc.vec.Vec (alloc.vec.Vec Std.U32))
    wire.Abort)
  := do
  let i := Slice.len replies
  let out := alloc.vec.Vec.with_capacity (alloc.vec.Vec Std.U32) i
  let i1 := Slice.len replies
  let (out1, ok1) ←
    finish.read_all_loop { start := 0#usize, «end» := i1 } replies n out true
  if ok1
  then ok (core.result.Result.Ok out1)
  else ok (core.result.Result.Err wire.Abort.Malformed)

/-- [gyre_helped::finish::{gyre_helped::finish::Session}::open]:
    Source: 'gyre-helped/src/finish.rs' -/
def _root_.gyre_helped.finish.Session.open
  («public» : key.Public) (handed : hand_off.Handed) (place : Std.Usize)
  (lane : Std.Usize) (formatted : Slice Std.U8) :
  Result (core.result.Result (finish.Session × (alloc.vec.Vec Std.U8))
    wire.Abort)
  := do
  let i := alloc.vec.Vec.len handed.shares
  if place >= i
  then ok (core.result.Result.Err wire.Abort.Rule)
  else
    let v ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        (alloc.vec.Vec Std.U32))) handed.shares place
    let i1 := alloc.vec.Vec.len v
    if lane >= i1
    then ok (core.result.Result.Err wire.Abort.Rule)
    else
      let v1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec Bool)) handed.void place
      let b ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Bool) v1
          lane
      if b
      then ok (core.result.Result.Err wire.Abort.Rule)
      else
        let group ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
            handed.request.groups place
        let i2 ← lift (UScalar.cast .U32 lane)
        let v2 ←
          alloc.vec.CloneVec.clone core.clone.CloneU32 handed.request.signers
        let a ← mldsa.hash.mu_internal «public».stock.tr formatted
        let v3 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            (alloc.vec.Vec (alloc.vec.Vec Std.U32))) handed.d_low place
        let v4 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            (alloc.vec.Vec Std.U32)) v3 lane
        let v5 ← alloc.vec.CloneVec.clone core.clone.CloneU32 v4
        let v6 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            (alloc.vec.Vec (alloc.vec.Vec Std.U32))) handed.shares place
        let v7 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            (alloc.vec.Vec Std.U32)) v6 lane
        let v8 ← alloc.vec.CloneVec.clone core.clone.CloneU32 v7
        let i3 ← lift (UScalar.cast .U32 lane)
        let a1 ← sign.first_link handed.label group i3 formatted
        let a2 := Array.repeat 64#usize 0#u8
        let a3 := Array.repeat 256#usize 0#u32
        let i4 ← lift (UScalar.cast .U32 lane)
        let request ← sign.request_one handed.label group i4 formatted
        ok (core.result.Result.Ok
          ({
             label := handed.label,
             group,
             lane := i2,
             signers := v2,
             mu := a,
             d_low := v5,
             share := v8,
             chain := a1,
             e := (alloc.vec.Vec.new Std.U32),
             w1 := (alloc.vec.Vec.new Std.U32),
             c_tilde := a2,
             c_hat := a3,
             psi := (alloc.vec.Vec.new Std.U32),
             psi2 := (alloc.vec.Vec.new Std.U32)
           }, request))

/-- [gyre_helped::finish::{gyre_helped::finish::Session}::sum]: loop body 1:
    Source: 'gyre-helped/src/finish.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.finish.Session.sum_loop0_loop0.body
  (parts : alloc.vec.Vec (alloc.vec.Vec Std.U32)) (q : Std.Usize)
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
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) out c
    let v ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U32)) parts q
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v c
    let i2 ← mldsa.ring.add i i1
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
        out c
    let out1 := index_mut_back i2
    ok (cont (iter1, out1))

/-- [gyre_helped::finish::{gyre_helped::finish::Session}::sum]: loop 1:
    Source: 'gyre-helped/src/finish.rs' -/
@[rust_loop]
def _root_.gyre_helped.finish.Session.sum_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (parts : alloc.vec.Vec (alloc.vec.Vec Std.U32)) (out : alloc.vec.Vec Std.U32)
  (q : Std.Usize) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1) => finish.Session.sum_loop0_loop0.body parts q iter1
      out1)
    (iter, out)

/-- [gyre_helped::finish::{gyre_helped::finish::Session}::sum]: loop body 0:
    Source: 'gyre-helped/src/finish.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.finish.Session.sum_loop0.body
  (n : Std.Usize) (parts : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some q =>
    let out1 ←
      finish.Session.sum_loop0_loop0 { start := 0#usize, «end» := n } parts out
        q
    ok (cont (iter1, out1))

/-- [gyre_helped::finish::{gyre_helped::finish::Session}::sum]: loop 0:
    Source: 'gyre-helped/src/finish.rs' -/
@[rust_loop]
def _root_.gyre_helped.finish.Session.sum_loop0
  (iter : core.ops.range.Range Std.Usize) (n : Std.Usize)
  (parts : alloc.vec.Vec (alloc.vec.Vec Std.U32)) (out : alloc.vec.Vec Std.U32)
  :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1) => finish.Session.sum_loop0.body n parts iter1 out1)
    (iter, out)

/-- [gyre_helped::finish::{gyre_helped::finish::Session}::sum]:
    Source: 'gyre-helped/src/finish.rs' -/
def _root_.gyre_helped.finish.Session.sum
  (self : finish.Session) (replies : Slice (alloc.vec.Vec Std.U8))
  (n : Std.Usize) :
  Result (core.result.Result (alloc.vec.Vec Std.U32) wire.Abort)
  := do
  let i := Slice.len replies
  let i1 := alloc.vec.Vec.len self.signers
  if i != i1
  then ok (core.result.Result.Err wire.Abort.Malformed)
  else
    let r ← finish.read_all replies n
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let out ← alloc.vec.from_elem core.clone.CloneU32 0#u32 n
      let i2 := alloc.vec.Vec.len val
      let out1 ←
        finish.Session.sum_loop0 { start := 0#usize, «end» := i2 } n val out
      ok (core.result.Result.Ok out1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U32) (core.convert.FromSame wire.Abort) residual

/-- [gyre_helped::finish::{gyre_helped::finish::Session}::sum_one]: loop body 0:
    Source: 'gyre-helped/src/finish.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.finish.Session.sum_one_loop.body
  (self : finish.Session) (iter : core.ops.range.Range Std.Usize)
  (e : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done e)
  | some c =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) e c
    let i1 ← sign.AT_E
    let i2 ← i1 + c
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
        self.share i2
    let i4 ← mldsa.ring.add i i3
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32) e
        c
    let e1 := index_mut_back i4
    ok (cont (iter1, e1))

/-- [gyre_helped::finish::{gyre_helped::finish::Session}::sum_one]: loop 0:
    Source: 'gyre-helped/src/finish.rs' -/
@[rust_loop]
def _root_.gyre_helped.finish.Session.sum_one_loop
  (iter : core.ops.range.Range Std.Usize) (self : finish.Session)
  (e : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, e1) => finish.Session.sum_one_loop.body self iter1 e1)
    (iter, e)

/-- [gyre_helped::finish::{gyre_helped::finish::Session}::sum_one]:
    Source: 'gyre-helped/src/finish.rs' -/
def _root_.gyre_helped.finish.Session.sum_one
  (self : finish.Session) (replies : Slice (alloc.vec.Vec Std.U8)) :
  Result (core.result.Result (alloc.vec.Vec Std.U32) wire.Abort)
  := do
  let r ← finish.Session.sum self replies key.E_VALUES
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let e ←
      finish.Session.sum_one_loop { start := 0#usize, «end» := key.E_VALUES }
        self val
    ok (core.result.Result.Ok e)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (alloc.vec.Vec Std.U32) (core.convert.FromSame wire.Abort) residual

/-- [gyre_helped::finish::{gyre_helped::finish::Session}::claim_one]:
    Source: 'gyre-helped/src/finish.rs' -/
def _root_.gyre_helped.finish.Session.claim_one
  (self : finish.Session) (e : Slice Std.U32) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) wire.Abort) ×
    finish.Session)
  := do
  let i := Slice.len e
  if i != key.E_VALUES
  then ok (core.result.Result.Err wire.Abort.Malformed, self)
  else
    let digits ← sign.digits_of e
    let s := alloc.vec.Vec.deref self.d_low
    let s1 := alloc.vec.Vec.deref digits
    let v ← public_test.w1_of s s1
    let s2 := alloc.vec.Vec.deref v
    let (c_tilde, c_hat) ← sign.challenge self.mu s2
    let a ← sign.next_link self.chain e
    let v1 ← alloc.slice.Slice.to_vec core.clone.CloneU32 e
    let v2 ← sign.request_two self.label self.group self.lane e
    ok (core.result.Result.Ok v2,
      { self with chain := a, e := v1, w1 := v, c_tilde, c_hat })

/-- [gyre_helped::finish::{gyre_helped::finish::Session}::sum_two]: loop body 0:
    Source: 'gyre-helped/src/finish.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.finish.Session.sum_two_loop0.body
  (v : alloc.vec.Vec Std.U32) (both : alloc.vec.Vec Std.U32)
  (iter : core.ops.range.Range Std.Usize) (psi : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done psi)
  | some c =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) both
        c
    let i1 ← sign.AT_XI + c
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v i1
    let i3 ← mldsa.ring.add i i2
    let psi1 ← alloc.vec.Vec.push psi i3
    ok (cont (iter1, psi1))

/-- [gyre_helped::finish::{gyre_helped::finish::Session}::sum_two]: loop 0:
    Source: 'gyre-helped/src/finish.rs' -/
@[rust_loop]
def _root_.gyre_helped.finish.Session.sum_two_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U32)
  (both : alloc.vec.Vec Std.U32) (psi : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, psi1) => finish.Session.sum_two_loop0.body v both iter1 psi1)
    (iter, psi)

/-- [gyre_helped::finish::{gyre_helped::finish::Session}::sum_two]: loop body 1:
    Source: 'gyre-helped/src/finish.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.finish.Session.sum_two_loop1.body
  (v : alloc.vec.Vec Std.U32) (both : alloc.vec.Vec Std.U32)
  (ct1 : alloc.vec.Vec Std.U32) (iter : core.ops.range.Range Std.Usize)
  (psi2 : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done psi2)
  | some c =>
    let i ← key.N1 + c
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) both
        i
    let i2 ← sign.AT_X + c
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v i2
    let i4 ← mldsa.ring.add i1 i3
    let i5 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) ct1 c
    let i6 ← mldsa.ring.mul 16#u32 i5
    let i7 ← mldsa.ring.sub i4 i6
    let psi21 ← alloc.vec.Vec.push psi2 i7
    ok (cont (iter1, psi21))

/-- [gyre_helped::finish::{gyre_helped::finish::Session}::sum_two]: loop 1:
    Source: 'gyre-helped/src/finish.rs' -/
@[rust_loop]
def _root_.gyre_helped.finish.Session.sum_two_loop1
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U32)
  (both : alloc.vec.Vec Std.U32) (ct1 : alloc.vec.Vec Std.U32)
  (psi2 : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, psi21) => finish.Session.sum_two_loop1.body v both ct1 iter1
      psi21)
    (iter, psi2)

/-- [gyre_helped::finish::{gyre_helped::finish::Session}::sum_two]:
    Source: 'gyre-helped/src/finish.rs' -/
def _root_.gyre_helped.finish.Session.sum_two
  (self : finish.Session) («public» : key.Public)
  (replies : Slice (alloc.vec.Vec Std.U8)) :
  Result (core.result.Result ((alloc.vec.Vec Std.U32) × (alloc.vec.Vec
    Std.U32)) wire.Abort)
  := do
  let i := alloc.vec.Vec.len self.e
  if i != key.E_VALUES
  then ok (core.result.Result.Err wire.Abort.Step)
  else
    let i1 ← key.N1 + key.N2
    let r ← finish.Session.sum self replies i1
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let ct1 ← key.Public.ct «public» self.c_hat
      let psi := alloc.vec.Vec.with_capacity Std.U32 key.N1
      let psi1 ←
        finish.Session.sum_two_loop0 { start := 0#usize, «end» := key.N1 }
          self.share val psi
      let psi2 := alloc.vec.Vec.with_capacity Std.U32 key.N2
      let psi21 ←
        finish.Session.sum_two_loop1 { start := 0#usize, «end» := key.N2 }
          self.share val ct1 psi2
      ok (core.result.Result.Ok (psi1, psi21))
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        ((alloc.vec.Vec Std.U32) × (alloc.vec.Vec Std.U32))
        (core.convert.FromSame wire.Abort) residual

/-- [gyre_helped::finish::{gyre_helped::finish::Session}::claim_two]:
    Source: 'gyre-helped/src/finish.rs' -/
def _root_.gyre_helped.finish.Session.claim_two
  (self : finish.Session) («public» : key.Public) (psi : Slice Std.U32)
  (psi2 : Slice Std.U32) :
  Result ((core.result.Result ((alloc.vec.Vec Std.U8) × Bool) wire.Abort) ×
    finish.Session)
  := do
  let i := alloc.vec.Vec.len self.e
  if i != key.E_VALUES
  then ok (core.result.Result.Err wire.Abort.Step, self)
  else
    let i1 := Slice.len psi
    if i1 != key.N1
    then ok (core.result.Result.Err wire.Abort.Step, self)
    else
      let i2 := Slice.len psi2
      if i2 != key.N2
      then ok (core.result.Result.Err wire.Abort.Step, self)
      else
        let s := alloc.vec.Vec.deref self.d_low
        let s1 := alloc.vec.Vec.deref self.w1
        let v ← key.Public.ct0 «public» self.c_hat
        let s2 := alloc.vec.Vec.deref v
        let passes ← public_test.test s s1 psi psi2 s2
        let claim ← alloc.slice.Slice.to_vec core.clone.CloneU32 psi
        let claim1 ←
          alloc.vec.Vec.extend_from_slice core.clone.CloneU32 claim psi2
        let s3 := alloc.vec.Vec.deref claim1
        let a ← sign.next_link self.chain s3
        let v1 ← alloc.slice.Slice.to_vec core.clone.CloneU32 psi
        let v2 ← alloc.slice.Slice.to_vec core.clone.CloneU32 psi2
        let v3 ← sign.request_three self.label self.group self.lane psi psi2
        ok (core.result.Result.Ok (v3, passes),
          { self with chain := a, psi := v1, psi2 := v2 })

/-- [gyre_helped::finish::{gyre_helped::finish::Session}::round_two]:
    Source: 'gyre-helped/src/finish.rs' -/
def _root_.gyre_helped.finish.Session.round_two
  (self : finish.Session) (replies : Slice (alloc.vec.Vec Std.U8)) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) wire.Abort) ×
    finish.Session)
  := do
  let r ← finish.Session.sum_one self replies
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let s := alloc.vec.Vec.deref val
    finish.Session.claim_one self s
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame wire.Abort) residual
    ok (r1, self)

/-- [gyre_helped::finish::{gyre_helped::finish::Session}::round_three]:
    Source: 'gyre-helped/src/finish.rs' -/
def _root_.gyre_helped.finish.Session.round_three
  (self : finish.Session) («public» : key.Public)
  (replies : Slice (alloc.vec.Vec Std.U8)) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) wire.Abort) ×
    finish.Session)
  := do
  let r ← finish.Session.sum_two self «public» replies
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (psi, psi2) := val
    let s := alloc.vec.Vec.deref psi
    let s1 := alloc.vec.Vec.deref psi2
    let (r1, self1) ← finish.Session.claim_two self «public» s s1
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let (request, passes) := val1
      if passes
      then ok (core.result.Result.Ok request, self1)
      else ok (core.result.Result.Err wire.Abort.Failed, self1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame wire.Abort) residual
      ok (r2, self1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame wire.Abort) residual
    ok (r1, self)

/-- [gyre_helped::finish::{gyre_helped::finish::Session}::locks]: loop body 0:
    Source: 'gyre-helped/src/finish.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.finish.Session.locks_loop0.body
  (v : alloc.vec.Vec Std.U32) (all : alloc.vec.Vec Std.U32)
  (iter : core.ops.range.Range Std.Usize) (masked : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done masked)
  | some c =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) all c
    let i1 ← sign.AT_M
    let i2 ← i1 + c
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v i2
    let i4 ← mldsa.ring.add i i3
    let masked1 ← alloc.vec.Vec.push masked i4
    ok (cont (iter1, masked1))

/-- [gyre_helped::finish::{gyre_helped::finish::Session}::locks]: loop 0:
    Source: 'gyre-helped/src/finish.rs' -/
@[rust_loop]
def _root_.gyre_helped.finish.Session.locks_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U32)
  (all : alloc.vec.Vec Std.U32) (masked : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, masked1) => finish.Session.locks_loop0.body v all iter1
      masked1)
    (iter, masked)

/-- [gyre_helped::finish::{gyre_helped::finish::Session}::locks]: loop body 1:
    Source: 'gyre-helped/src/finish.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.finish.Session.locks_loop1.body
  (v : alloc.vec.Vec Std.U32) (all : alloc.vec.Vec Std.U32)
  (iter : core.ops.range.Range Std.Usize)
  (locks : alloc.vec.Vec (extension.Ext 11#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (extension.Ext 11#usize))) (alloc.vec.Vec (extension.Ext 11#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done locks)
  | some q =>
    let s := alloc.vec.Vec.deref all
    let i ← 11#usize * q
    let i1 ← key.M_VALUES + i
    let sum ← extension.Ext.at 11#usize s i1
    let s1 := alloc.vec.Vec.deref v
    let i2 ← 11#usize * q
    let i3 ← sign.AT_TAGS
    let i4 ← i3 + i2
    let e ← extension.Ext.at 11#usize s1 i4
    let e1 ← extension.Ext.plus sum e
    let locks1 ← alloc.vec.Vec.push locks e1
    ok (cont (iter1, locks1))

/-- [gyre_helped::finish::{gyre_helped::finish::Session}::locks]: loop 1:
    Source: 'gyre-helped/src/finish.rs' -/
@[rust_loop]
def _root_.gyre_helped.finish.Session.locks_loop1
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U32)
  (all : alloc.vec.Vec Std.U32)
  (locks : alloc.vec.Vec (extension.Ext 11#usize)) :
  Result (alloc.vec.Vec (extension.Ext 11#usize))
  := do
  loop
    (fun (iter1, locks1) => finish.Session.locks_loop1.body v all iter1 locks1)
    (iter, locks)

/-- [gyre_helped::finish::{gyre_helped::finish::Session}::locks]:
    Source: 'gyre-helped/src/finish.rs' -/
def _root_.gyre_helped.finish.Session.locks
  (self : finish.Session) (replies : Slice (alloc.vec.Vec Std.U8)) :
  Result (core.result.Result ((alloc.vec.Vec Std.U32) × (alloc.vec.Vec
    (extension.Ext 11#usize))) wire.Abort)
  := do
  let i := alloc.vec.Vec.len self.psi
  if i != key.N1
  then ok (core.result.Result.Err wire.Abort.Step)
  else
    let t := alloc.vec.Vec.len self.signers
    let i1 ← 11#usize * t
    let i2 ← key.M_VALUES + i1
    let r ← finish.Session.sum self replies i2
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let masked := alloc.vec.Vec.with_capacity Std.U32 key.M_VALUES
      let masked1 ←
        finish.Session.locks_loop0 { start := 0#usize, «end» := key.M_VALUES }
          self.share val masked
      let locks := alloc.vec.Vec.with_capacity (extension.Ext 11#usize) t
      let locks1 ←
        finish.Session.locks_loop1 { start := 0#usize, «end» := t } self.share
          val locks
      ok (core.result.Result.Ok (masked1, locks1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        ((alloc.vec.Vec Std.U32) × (alloc.vec.Vec (extension.Ext 11#usize)))
        (core.convert.FromSame wire.Abort) residual

/-- [gyre_helped::finish::{gyre_helped::finish::Session}::unlock]: loop body 1:
    Source: 'gyre-helped/src/finish.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.finish.Session.unlock_loop0_loop0.body
  (hide : alloc.vec.Vec Std.U32) (iter : core.ops.range.Range Std.Usize)
  (packed : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done packed)
  | some c =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
        packed c
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) hide
        c
    let i2 ← mldsa.ring.sub i i1
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
        packed c
    let packed1 := index_mut_back i2
    ok (cont (iter1, packed1))

/-- [gyre_helped::finish::{gyre_helped::finish::Session}::unlock]: loop 1:
    Source: 'gyre-helped/src/finish.rs' -/
@[rust_loop]
def _root_.gyre_helped.finish.Session.unlock_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (packed : alloc.vec.Vec Std.U32)
  (hide : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, packed1) => finish.Session.unlock_loop0_loop0.body hide iter1
      packed1)
    (iter, packed)

/-- [gyre_helped::finish::{gyre_helped::finish::Session}::unlock]: loop body 0:
    Source: 'gyre-helped/src/finish.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.finish.Session.unlock_loop0.body
  (v : alloc.vec.Vec Std.U32) (a : Array Std.U8 64#usize)
  (locks : alloc.vec.Vec (extension.Ext 11#usize))
  (iter : core.ops.range.Range Std.Usize) (packed : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done packed)
  | some q =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v q
    let e ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (extension.Ext
        11#usize)) locks q
    let hide ← sign.unlocking a i e
    let packed1 ←
      finish.Session.unlock_loop0_loop0
        { start := 0#usize, «end» := key.M_VALUES } packed hide
    ok (cont (iter1, packed1))

/-- [gyre_helped::finish::{gyre_helped::finish::Session}::unlock]: loop 0:
    Source: 'gyre-helped/src/finish.rs' -/
@[rust_loop]
def _root_.gyre_helped.finish.Session.unlock_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U32)
  (a : Array Std.U8 64#usize) (packed : alloc.vec.Vec Std.U32)
  (locks : alloc.vec.Vec (extension.Ext 11#usize)) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, packed1) => finish.Session.unlock_loop0.body v a locks iter1
      packed1)
    (iter, packed)

/-- [gyre_helped::finish::{gyre_helped::finish::Session}::unlock]:
    Source: 'gyre-helped/src/finish.rs' -/
def _root_.gyre_helped.finish.Session.unlock
  (self : finish.Session) (replies : Slice (alloc.vec.Vec Std.U8)) :
  Result (core.result.Result (alloc.vec.Vec Std.U32) wire.Abort)
  := do
  let r ← finish.Session.locks self replies
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (packed, locks) := val
    let i := alloc.vec.Vec.len self.signers
    let packed1 ←
      finish.Session.unlock_loop0 { start := 0#usize, «end» := i } self.signers
        self.chain packed locks
    let s := alloc.vec.Vec.deref packed1
    let v ← finish.unpack_mask s
    ok (core.result.Result.Ok v)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (alloc.vec.Vec Std.U32) (core.convert.FromSame wire.Abort) residual

/-- [gyre_helped::finish::{gyre_helped::finish::Session}::chain]:
    Source: 'gyre-helped/src/finish.rs' -/
def _root_.gyre_helped.finish.Session.impl.chain
  (self : finish.Session) : Result (Array Std.U8 64#usize) := do
  ok self.chain

/-- [gyre_helped::finish::{gyre_helped::finish::Session}::finish]:
    Source: 'gyre-helped/src/finish.rs' -/
def _root_.gyre_helped.finish.Session.finish
  (self : finish.Session) («public» : key.Public)
  (replies : Slice (alloc.vec.Vec Std.U8)) :
  Result (core.result.Result (alloc.vec.Vec Std.U8) wire.Abort)
  := do
  let r ← finish.Session.unlock self replies
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let s := alloc.vec.Vec.deref self.psi
    let s1 := alloc.vec.Vec.deref val
    let z ← public_test.response s s1
    let s2 ← lift (Array.to_slice self.c_tilde)
    let c ← mldsa.sample.challenge key.SET s2
    let s3 ← lift (Array.to_slice «public».t1)
    let s4 ← lift (Array.to_slice self.c_tilde)
    let s5 := alloc.vec.Vec.deref z
    let s6 := alloc.vec.Vec.deref self.w1
    let o ← public_test.signature «public».stock.a s3 s4 c s5 s6
    match o with
    | none => ok (core.result.Result.Err wire.Abort.Signature)
    | some sig => ok (core.result.Result.Ok sig)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (alloc.vec.Vec Std.U8) (core.convert.FromSame wire.Abort) residual

/-- [gyre_helped::finish::{gyre_helped::finish::Session}::c_tilde]:
    Source: 'gyre-helped/src/finish.rs' -/
def _root_.gyre_helped.finish.Session.impl.c_tilde
  (self : finish.Session) : Result (Array Std.U8 64#usize) := do
  ok self.c_tilde

end gyre_helped
