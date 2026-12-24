-- Written by code/translate.sh from the crate gyre. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Gyre.Types
import Rust.Gyre.Ext
import Rust.Gyre.Funs.Band
import Rust.Gyre.Funs.Circuit
import Rust.Gyre.Funs.Field
import Rust.Gyre.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace gyre

variable [X : Ext]

/-- [gyre::finish::below]: loop body 0:
    Source: 'gyre/src/finish.rs' -/
@[rust_loop_body]
def _root_.gyre.finish.below_loop.body
  (v : Slice Std.U32) (bound : Std.U32) (iter : core.ops.range.Range Std.Usize)
  (ok1 : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done ok1)
  | some i =>
    let i1 ← Slice.index_usize v i
    if i1 >= bound
    then ok (cont (iter1, false))
    else ok (cont (iter1, ok1))

/-- [gyre::finish::below]: loop 0:
    Source: 'gyre/src/finish.rs' -/
@[rust_loop]
def _root_.gyre.finish.below_loop
  (iter : core.ops.range.Range Std.Usize) (v : Slice Std.U32) (bound : Std.U32)
  (ok1 : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, ok2) => finish.below_loop.body v bound iter1 ok2)
    (iter, ok1)

/-- [gyre::finish::below]:
    Source: 'gyre/src/finish.rs' -/
def _root_.gyre.finish.below (v : Slice Std.U32) (bound : Std.U32) : Result Bool := do
  let i := Slice.len v
  finish.below_loop { start := 0#usize, «end» := i } v bound true

/-- [gyre::finish::element]: loop body 0:
    Source: 'gyre/src/finish.rs' -/
@[rust_loop_body]
def _root_.gyre.finish.element_loop.body
  (v : Slice Std.U32) (i : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : Array Std.U32 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U32
    256#usize)) (Array Std.U32 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let i1 ← 256#usize * i
    let i2 ← i1 + j
    let i3 ← Slice.index_usize v i2
    let a ← Array.update out j i3
    ok (cont (iter1, a))

/-- [gyre::finish::element]: loop 0:
    Source: 'gyre/src/finish.rs' -/
@[rust_loop]
def _root_.gyre.finish.element_loop
  (iter : core.ops.range.Range Std.Usize) (v : Slice Std.U32) (i : Std.Usize)
  (out : Array Std.U32 256#usize) :
  Result (Array Std.U32 256#usize)
  := do
  loop
    (fun (iter1, out1) => finish.element_loop.body v i iter1 out1)
    (iter, out)

/-- [gyre::finish::element]:
    Source: 'gyre/src/finish.rs' -/
def _root_.gyre.finish.element
  (v : Slice Std.U32) (i : Std.Usize) : Result (Array Std.U32 256#usize) := do
  let out := Array.repeat 256#usize 0#u32
  finish.element_loop { start := 0#usize, «end» := 256#usize } v i out

/-- [gyre::finish::PK_BYTES]
    Source: 'gyre/src/finish.rs' -/
@[global_simps, irreducible] def _root_.gyre.finish.PK_BYTES : Std.Usize := 1952#usize

/-- [gyre::finish::SET]
    Source: 'gyre/src/finish.rs' -/
@[global_simps, irreducible]
def _root_.gyre.finish.SET : mldsa.params.Set := mldsa.params.Set.MlDsa65

/-- [gyre::finish::{gyre::finish::Key}::new]: loop body 0:
    Source: 'gyre/src/finish.rs' -/
@[rust_loop_body]
def _root_.gyre.finish.Key.new_loop.body
  (t : Slice Std.U32) (iter : core.ops.range.Range Std.Usize)
  (high : Array (Array Std.U32 256#usize) 6#usize)
  (low : Array (Array Std.U32 256#usize) 6#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U32
    256#usize) 6#usize) × (Array (Array Std.U32 256#usize) 6#usize)) ((Array
    (Array Std.U32 256#usize) 6#usize) × (Array (Array Std.U32 256#usize)
    6#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (high, low))
  | some i =>
    let a ← finish.element t i
    let (t1, t0) ← mldsa.round.power2rounds a
    let a1 ← Array.update high i t1
    let a2 ← mldsa.ring.lifted t0
    let low1 ← Array.update low i a2
    let (a3, index_mut_back) ← Array.index_mut_usize low1 i
    let a4 ← mldsa.ring.ntt a3
    let a5 := index_mut_back a4
    ok (cont (iter1, a1, a5))

/-- [gyre::finish::{gyre::finish::Key}::new]: loop 0:
    Source: 'gyre/src/finish.rs' -/
@[rust_loop]
def _root_.gyre.finish.Key.new_loop
  (iter : core.ops.range.Range Std.Usize) (t : Slice Std.U32)
  (high : Array (Array Std.U32 256#usize) 6#usize)
  (low : Array (Array Std.U32 256#usize) 6#usize) :
  Result ((Array (Array Std.U32 256#usize) 6#usize) × (Array (Array Std.U32
    256#usize) 6#usize))
  := do
  loop
    (fun (iter1, high1, low1) => finish.Key.new_loop.body t iter1 high1 low1)
    (iter, high, low)

/-- [gyre::finish::{gyre::finish::Key}::new]:
    Source: 'gyre/src/finish.rs' -/
def _root_.gyre.finish.Key.new
  (rho : Array Std.U8 32#usize) (t : Slice Std.U32) :
  Result (Option finish.Key)
  := do
  let i := Slice.len t
  if i != circuit.N2
  then ok none
  else
    let b ← finish.below t mldsa.ring.Q
    if b
    then
      let a := Array.repeat 256#usize 0#u32
      let high := Array.repeat 6#usize a
      let a1 := Array.repeat 256#usize 0#u32
      let low := Array.repeat 6#usize a1
      let (high1, low1) ←
        finish.Key.new_loop { start := 0#usize, «end» := 6#usize } t high low
      let encoded ← alloc.vec.from_elem core.clone.CloneU8 0#u8 finish.PK_BYTES
      let s ← lift (Array.to_slice high1)
      let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut encoded)
      let s2 ← mldsa.encode.pk_encode finish.SET rho s s1
      let encoded1 := deref_mut_back s2
      let s3 := alloc.vec.Vec.deref encoded1
      let o ← mldsa.verify.PublicKey.expand finish.SET s3
      let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let v ← alloc.slice.Slice.to_vec core.clone.CloneU32 t
        ok (some
          { rho, t := v, encoded := encoded1, stock := val, low := low1 })
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
          finish.Key residual
    else ok none

/-- [gyre::finish::SIG_BYTES]
    Source: 'gyre/src/finish.rs' -/
@[global_simps, irreducible] def _root_.gyre.finish.SIG_BYTES : Std.Usize := 3309#usize

/-- [gyre::finish::{gyre::finish::Doubt}::signature]: loop body 0:
    Source: 'gyre/src/finish.rs' -/
@[rust_loop_body]
def _root_.gyre.finish.Doubt.signature_loop.body
  (flat : alloc.vec.Vec Std.U32) (iter : core.ops.range.Range Std.Usize)
  (z : Array (Array Std.U32 256#usize) 5#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U32
    256#usize) 5#usize)) (Array (Array Std.U32 256#usize) 5#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done z)
  | some i =>
    let s := alloc.vec.Vec.deref flat
    let a ← finish.element s i
    let a1 ← Array.update z i a
    ok (cont (iter1, a1))

/-- [gyre::finish::{gyre::finish::Doubt}::signature]: loop 0:
    Source: 'gyre/src/finish.rs' -/
@[rust_loop]
def _root_.gyre.finish.Doubt.signature_loop
  (iter : core.ops.range.Range Std.Usize) (flat : alloc.vec.Vec Std.U32)
  (z : Array (Array Std.U32 256#usize) 5#usize) :
  Result (Array (Array Std.U32 256#usize) 5#usize)
  := do
  loop
    (fun (iter1, z1) => finish.Doubt.signature_loop.body flat iter1 z1)
    (iter, z)

/-- [gyre::finish::{gyre::finish::Doubt}::signature]:
    Source: 'gyre/src/finish.rs' -/
def _root_.gyre.finish.Doubt.signature
  (self : finish.Doubt) (key : finish.Key) (challenge : finish.Challenge)
  (m : Slice Std.U32) :
  Result (Option (alloc.vec.Vec Std.U8))
  := do
  let s := alloc.vec.Vec.deref self.psi
  let flat ← band.response s m
  let a := Array.repeat 256#usize 0#u32
  let z := Array.repeat 5#usize a
  let z1 ←
    finish.Doubt.signature_loop { start := 0#usize, «end» := 5#usize } flat z
  let sig ← alloc.vec.from_elem core.clone.CloneU8 0#u8 finish.SIG_BYTES
  let s1 ← lift (Array.to_slice challenge.hash)
  let s2 ← lift (Array.to_slice z1)
  let s3 ← lift (Array.to_slice challenge.w1)
  let (s4, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut sig)
  let (b, s5) ← mldsa.verify.PublicKey.assemble key.stock s1 s2 s3 s4
  if b
  then let sig1 := deref_mut_back s5
       ok (some sig1)
  else ok none

/-- [gyre::finish::signature]: loop body 0:
    Source: 'gyre/src/finish.rs' -/
@[rust_loop_body]
def _root_.gyre.finish.signature_loop.body
  (psi : Slice Std.U32) (opened : Slice Std.U32)
  (iter : core.ops.range.Range Std.Usize)
  (z : Array (Array Std.U32 256#usize) 5#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U32
    256#usize) 5#usize)) (Array (Array Std.U32 256#usize) 5#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done z)
  | some c =>
    let i ← c / 2#usize
    let i1 ← Slice.index_usize opened i
    let i2 ← c % 2#usize
    let i3 ← 10#usize * i2
    let i4 ← i1 >>> i3
    let raised ← i4 % 1024#u32
    let i5 ← Slice.index_usize psi c
    let i6 ← i5 / 8#u32
    let i7 ← mldsa.ring.add i6 288#u32
    let i8 ← circuit.CENTRE + raised
    let i9 ← mldsa.ring.sub i7 i8
    let i10 ← c / 256#usize
    let i11 ← c % 256#usize
    let (a, index_mut_back) ← Array.index_mut_usize z i10
    let a1 ← Array.update a i11 i9
    let a2 := index_mut_back a1
    ok (cont (iter1, a2))

/-- [gyre::finish::signature]: loop 0:
    Source: 'gyre/src/finish.rs' -/
@[rust_loop]
def _root_.gyre.finish.signature_loop
  (iter : core.ops.range.Range Std.Usize) (psi : Slice Std.U32)
  (opened : Slice Std.U32) (z : Array (Array Std.U32 256#usize) 5#usize) :
  Result (Array (Array Std.U32 256#usize) 5#usize)
  := do
  loop
    (fun (iter1, z1) => finish.signature_loop.body psi opened iter1 z1)
    (iter, z)

/-- [gyre::finish::signature]:
    Source: 'gyre/src/finish.rs' -/
def _root_.gyre.finish.signature
  (key : finish.Key) (challenge : finish.Challenge) (psi : Slice Std.U32)
  (opened : Slice Std.U32) :
  Result (Option (alloc.vec.Vec Std.U8))
  := do
  let a := Array.repeat 256#usize 0#u32
  let z := Array.repeat 5#usize a
  let z1 ←
    finish.signature_loop { start := 0#usize, «end» := circuit.N1 } psi opened
      z
  let sig ← alloc.vec.from_elem core.clone.CloneU8 0#u8 finish.SIG_BYTES
  let s ← lift (Array.to_slice challenge.hash)
  let s1 ← lift (Array.to_slice z1)
  let s2 ← lift (Array.to_slice challenge.w1)
  let (s3, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut sig)
  let (b, s4) ← mldsa.verify.PublicKey.assemble key.stock s s1 s2 s3
  if b
  then let sig1 := deref_mut_back s4
       ok (some sig1)
  else ok none

/-- [gyre::finish::MASK_VALUES]
    Source: 'gyre/src/finish.rs' -/
@[global_simps, irreducible]
def _root_.gyre.finish.MASK_VALUES : Result Std.Usize := circuit.N1 / 2#usize

/-- [gyre::finish::{gyre::finish::Doubt}::accepts]:
    Source: 'gyre/src/finish.rs' -/
def _root_.gyre.finish.Doubt.accepts
  (self : finish.Doubt) (opened : Slice Std.U32) : Result Bool := do
  let b ← band.Band.opens self.band
  if b
  then
    let s := alloc.vec.Vec.deref self.d
    let s1 := alloc.vec.Vec.deref self.w1
    let s2 := alloc.vec.Vec.deref self.e
    let s3 := alloc.vec.Vec.deref self.psi
    band.Band.accepts self.band s s1 s2 s3 opened
  else ok false

/-- [gyre::finish::{gyre::finish::Doubt}::opens]:
    Source: 'gyre/src/finish.rs' -/
def _root_.gyre.finish.Doubt.opens (self : finish.Doubt) : Result Std.Usize := do
  let b ← band.Band.opens self.band
  if b
  then band.Band.len self.band
  else ok 0#usize

/-- [gyre::finish::GAMMA2]
    Source: 'gyre/src/finish.rs' -/
@[global_simps, irreducible] def _root_.gyre.finish.GAMMA2 : Std.I32 := 261888#i32

/-- [gyre::finish::BETA]
    Source: 'gyre/src/finish.rs' -/
@[global_simps, irreducible] def _root_.gyre.finish.BETA : Std.U32 := 196#u32

/-- [gyre::finish::accepts]: loop body 0:
    Source: 'gyre/src/finish.rs' -/
@[rust_loop_body]
def _root_.gyre.finish.accepts_loop0.body
  (opened : Slice Std.U32) (iter : core.ops.range.Range Std.Usize) (ok1 : Bool)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done ok1)
  | some c =>
    let i ← Slice.index_usize opened c
    let i1 ← 8#u32 * finish.BETA
    if i < i1
    then ok (cont (iter1, false))
    else
      let i2 ← Slice.index_usize opened c
      let i3 ← 8#u32 * finish.BETA
      let i4 ← mldsa.ring.Q - i3
      if i2 >= i4
      then ok (cont (iter1, false))
      else ok (cont (iter1, ok1))

/-- [gyre::finish::accepts]: loop 0:
    Source: 'gyre/src/finish.rs' -/
@[rust_loop]
def _root_.gyre.finish.accepts_loop0
  (iter : core.ops.range.Range Std.Usize) (opened : Slice Std.U32) (ok1 : Bool)
  :
  Result Bool
  := do
  loop
    (fun (iter1, ok2) => finish.accepts_loop0.body opened iter1 ok2)
    (iter, ok1)

/-- [gyre::finish::accepts]: loop body 2:
    Source: 'gyre/src/finish.rs' -/
@[rust_loop_body]
def _root_.gyre.finish.accepts_loop1_loop0.body
  (a : Array (Array Std.U32 256#usize) 6#usize) (opened : Slice Std.U32)
  (i : Std.Usize) (ct0 : Array Std.U32 256#usize)
  (iter : core.ops.range.Range Std.Usize) (ok1 : Bool) (hints : Std.I32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool × Std.I32) (Bool
    × Std.I32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (ok1, hints))
  | some j =>
    let i1 ← 256#usize * i
    let i2 ← circuit.N1 + i1
    let i3 ← i2 + j
    let i4 ← Slice.index_usize opened i3
    let a1 ← Array.index_usize a i
    let i5 ← Array.index_usize a1 j
    let i6 ← i4 + i5
    let i7 ← i6 / 16#u32
    let i8 ← lift (UScalar.hcast .I32 i7)
    let i9 ← lift (UScalar.hcast .I32 circuit.SHIFT)
    let v ← i8 - i9
    let i10 ← Array.index_usize ct0 j
    let i11 ← mldsa.ring.centre i10
    let near ← v + i11
    let (ok2, iter2) ←
      if v < (-261683)#i32
      then ok (false, iter1)
      else do
           let b ← if v > 261682#i32
                   then ok false
                   else ok ok1
           ok (b, iter1)
    let i12 ← near + 9#i32
    if i12 > finish.GAMMA2
    then let hints1 ← hints + 1#i32
         ok (cont (iter2, ok2, hints1))
    else
      let i13 ← near - 8#i32
      let i14 ← -. finish.GAMMA2
      if i13 <= i14
      then let hints1 ← hints + 1#i32
           ok (cont (iter2, ok2, hints1))
      else ok (cont (iter2, ok2, hints))

/-- [gyre::finish::accepts]: loop 2:
    Source: 'gyre/src/finish.rs' -/
@[rust_loop]
def _root_.gyre.finish.accepts_loop1_loop0
  (iter : core.ops.range.Range Std.Usize)
  (a : Array (Array Std.U32 256#usize) 6#usize) (opened : Slice Std.U32)
  (ok1 : Bool) (hints : Std.I32) (i : Std.Usize)
  (ct0 : Array Std.U32 256#usize) :
  Result (Bool × Std.I32)
  := do
  loop
    (fun (iter1, ok2, hints1) => finish.accepts_loop1_loop0.body a opened i ct0
      iter1 ok2 hints1)
    (iter, ok1, hints)

/-- [gyre::finish::accepts]: loop body 1:
    Source: 'gyre/src/finish.rs' -/
@[rust_loop_body]
def _root_.gyre.finish.accepts_loop1.body
  (key : finish.Key) (challenge : finish.Challenge) (opened : Slice Std.U32)
  (iter : core.ops.range.Range Std.Usize) (ok1 : Bool) (hints : Std.I32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool × Std.I32) (Bool
    × Std.I32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (ok1, hints))
  | some i =>
    let a ← Array.index_usize key.low i
    let ct0 ← mldsa.ring.multiply_out challenge.c a
    let (ok2, hints1) ←
      finish.accepts_loop1_loop0 { start := 0#usize, «end» := 256#usize }
        challenge.w1 opened ok1 hints i ct0
    ok (cont (iter1, ok2, hints1))

/-- [gyre::finish::accepts]: loop 1:
    Source: 'gyre/src/finish.rs' -/
@[rust_loop]
def _root_.gyre.finish.accepts_loop1
  (iter : core.ops.range.Range Std.Usize) (key : finish.Key)
  (challenge : finish.Challenge) (opened : Slice Std.U32) (ok1 : Bool)
  (hints : Std.I32) :
  Result (Bool × Std.I32)
  := do
  loop
    (fun (iter1, ok2, hints1) => finish.accepts_loop1.body key challenge opened
      iter1 ok2 hints1)
    (iter, ok1, hints)

/-- [gyre::finish::accepts]:
    Source: 'gyre/src/finish.rs' -/
def _root_.gyre.finish.accepts
  (key : finish.Key) (challenge : finish.Challenge) (opened : Slice Std.U32) :
  Result Bool
  := do
  let ok1 ←
    finish.accepts_loop0 { start := 0#usize, «end» := circuit.N1 } opened true
  let (ok2, hints) ←
    finish.accepts_loop1 { start := 0#usize, «end» := 6#usize } key challenge
      opened ok1 0#i32
  if ok2
  then ok (hints <= 55#i32)
  else ok false

/-- [gyre::finish::RESPONSE_VALUES]
    Source: 'gyre/src/finish.rs' -/
@[global_simps, irreducible]
def _root_.gyre.finish.RESPONSE_VALUES : Result Std.Usize := circuit.N1 + circuit.N2

/-- [gyre::finish::{gyre::finish::Doubt}::new]: loop body 1:
    Source: 'gyre/src/finish.rs' -/
@[rust_loop_body]
def _root_.gyre.finish.Doubt.new_loop0_loop0.body
  (a : Array (Array Std.U32 256#usize) 6#usize) (i : Std.Usize)
  (ct0 : Array Std.U32 256#usize) (iter : core.ops.range.Range Std.Usize)
  (w1 : alloc.vec.Vec Std.U32) (e : alloc.vec.Vec Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32) × (alloc.vec.Vec Std.I64)) ((alloc.vec.Vec Std.U32) ×
    (alloc.vec.Vec Std.I64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (w1, e))
  | some j =>
    let a1 ← Array.index_usize a i
    let i1 ← Array.index_usize a1 j
    let w11 ← alloc.vec.Vec.push w1 i1
    let i2 ← Array.index_usize ct0 j
    let i3 ← mldsa.ring.centre i2
    let i4 ← lift (IScalar.cast .I64 i3)
    let e1 ← alloc.vec.Vec.push e i4
    ok (cont (iter1, w11, e1))

/-- [gyre::finish::{gyre::finish::Doubt}::new]: loop 1:
    Source: 'gyre/src/finish.rs' -/
@[rust_loop]
def _root_.gyre.finish.Doubt.new_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (a : Array (Array Std.U32 256#usize) 6#usize) (w1 : alloc.vec.Vec Std.U32)
  (e : alloc.vec.Vec Std.I64) (i : Std.Usize) (ct0 : Array Std.U32 256#usize) :
  Result ((alloc.vec.Vec Std.U32) × (alloc.vec.Vec Std.I64))
  := do
  loop
    (fun (iter1, w11, e1) => finish.Doubt.new_loop0_loop0.body a i ct0 iter1
      w11 e1)
    (iter, w1, e)

/-- [gyre::finish::{gyre::finish::Doubt}::new]: loop body 0:
    Source: 'gyre/src/finish.rs' -/
@[rust_loop_body]
def _root_.gyre.finish.Doubt.new_loop0.body
  (key : finish.Key) (challenge : finish.Challenge)
  (iter : core.ops.range.Range Std.Usize) (w1 : alloc.vec.Vec Std.U32)
  (e : alloc.vec.Vec Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32) × (alloc.vec.Vec Std.I64)) ((alloc.vec.Vec Std.U32) ×
    (alloc.vec.Vec Std.I64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (w1, e))
  | some i =>
    let a ← Array.index_usize key.low i
    let ct0 ← mldsa.ring.multiply_out challenge.c a
    let (w11, e1) ←
      finish.Doubt.new_loop0_loop0 { start := 0#usize, «end» := 256#usize }
        challenge.w1 w1 e i ct0
    ok (cont (iter1, w11, e1))

/-- [gyre::finish::{gyre::finish::Doubt}::new]: loop 0:
    Source: 'gyre/src/finish.rs' -/
@[rust_loop]
def _root_.gyre.finish.Doubt.new_loop0
  (iter : core.ops.range.Range Std.Usize) (key : finish.Key)
  (challenge : finish.Challenge) (w1 : alloc.vec.Vec Std.U32)
  (e : alloc.vec.Vec Std.I64) :
  Result ((alloc.vec.Vec Std.U32) × (alloc.vec.Vec Std.I64))
  := do
  loop
    (fun (iter1, w11, e1) => finish.Doubt.new_loop0.body key challenge iter1
      w11 e1)
    (iter, w1, e)

/-- [gyre::finish::{gyre::finish::Doubt}::new]:
    Source: 'gyre/src/finish.rs' -/
def _root_.gyre.finish.Doubt.new
  (key : finish.Key) (challenge : finish.Challenge) (d : Slice Std.U32)
  (psi : Slice Std.U32) :
  Result finish.Doubt
  := do
  let w1 := alloc.vec.Vec.with_capacity Std.U32 circuit.N2
  let e := alloc.vec.Vec.with_capacity Std.I64 circuit.N2
  let (w11, e1) ←
    finish.Doubt.new_loop0 { start := 0#usize, «end» := 6#usize } key challenge
      w1 e
  let s := alloc.vec.Vec.deref w11
  let s1 := alloc.vec.Vec.deref e1
  let band1 ← band.Band.of d s s1 psi
  let v ← alloc.slice.Slice.to_vec core.clone.CloneU32 d
  let v1 ← alloc.slice.Slice.to_vec core.clone.CloneU32 psi
  ok { d := v, w1 := w11, e := e1, psi := v1, band := band1 }

/-- [gyre::finish::challenge]: loop body 0:
    Source: 'gyre/src/finish.rs' -/
@[rust_loop_body]
def _root_.gyre.finish.challenge_loop.body
  (d : Slice Std.U32) (opened : Slice Std.U32)
  (iter : core.ops.range.Range Std.Usize)
  (w1 : Array (Array Std.U32 256#usize) 6#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U32
    256#usize) 6#usize)) (Array (Array Std.U32 256#usize) 6#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done w1)
  | some c =>
    let i ← c / 5#usize
    let i1 ← Slice.index_usize opened i
    let i2 ← c % 5#usize
    let i3 ← 4#usize * i2
    let i4 ← i1 >>> i3
    let digit ← i4 % 16#u32
    let i5 ← digit + 17#u32
    let i6 ← Slice.index_usize d c
    let i7 ← i6 % 16#u32
    let i8 ← i5 - i7
    let i9 ← c / 256#usize
    let i10 ← c % 256#usize
    let (a, index_mut_back) ← Array.index_mut_usize w1 i9
    let i11 ← i8 % 16#u32
    let a1 ← Array.update a i10 i11
    let a2 := index_mut_back a1
    ok (cont (iter1, a2))

/-- [gyre::finish::challenge]: loop 0:
    Source: 'gyre/src/finish.rs' -/
@[rust_loop]
def _root_.gyre.finish.challenge_loop
  (iter : core.ops.range.Range Std.Usize) (d : Slice Std.U32)
  (opened : Slice Std.U32) (w1 : Array (Array Std.U32 256#usize) 6#usize) :
  Result (Array (Array Std.U32 256#usize) 6#usize)
  := do
  loop
    (fun (iter1, w11) => finish.challenge_loop.body d opened iter1 w11)
    (iter, w1)

/-- [gyre::finish::challenge]:
    Source: 'gyre/src/finish.rs' -/
def _root_.gyre.finish.challenge
  (mu : Array Std.U8 64#usize) (d : Slice Std.U32) (opened : Slice Std.U32) :
  Result finish.Challenge
  := do
  let a := Array.repeat 256#usize 0#u32
  let w1 := Array.repeat 6#usize a
  let w11 ←
    finish.challenge_loop { start := 0#usize, «end» := circuit.N2 } d opened w1
  let s ← lift (Array.to_slice w11)
  let hash1 ← mldsa.hash.commitment_hash finish.SET mu s
  let s1 ← lift (Array.to_slice hash1)
  let c ← mldsa.sample.challenge finish.SET s1
  let c1 ← mldsa.ring.ntt c
  ok { w1 := w11, hash := hash1, c := c1 }

/-- [gyre::finish::seed_of]: loop body 0:
    Source: 'gyre/src/finish.rs' -/
@[rust_loop_body]
def _root_.gyre.finish.seed_of_loop.body
  (opened : Slice Std.U32) (iter : core.ops.range.Range Std.Usize)
  (rho : Array Std.U8 32#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U8
    32#usize)) (Array Std.U8 32#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done rho)
  | some j =>
    let i ← Slice.index_usize opened j
    let i1 ← i % 256#u32
    let i2 ← 2#usize * j
    let i3 ← lift (UScalar.cast .U8 i1)
    let rho1 ← Array.update rho i2 i3
    let i4 ← Slice.index_usize opened j
    let i5 ← i4 / 256#u32
    let i6 ← i5 % 256#u32
    let i7 ← 2#usize * j
    let i8 ← i7 + 1#usize
    let i9 ← lift (UScalar.cast .U8 i6)
    let a ← Array.update rho1 i8 i9
    ok (cont (iter1, a))

/-- [gyre::finish::seed_of]: loop 0:
    Source: 'gyre/src/finish.rs' -/
@[rust_loop]
def _root_.gyre.finish.seed_of_loop
  (iter : core.ops.range.Range Std.Usize) (opened : Slice Std.U32)
  (rho : Array Std.U8 32#usize) :
  Result (Array Std.U8 32#usize)
  := do
  loop
    (fun (iter1, rho1) => finish.seed_of_loop.body opened iter1 rho1)
    (iter, rho)

/-- [gyre::finish::seed_of]:
    Source: 'gyre/src/finish.rs' -/
def _root_.gyre.finish.seed_of
  (opened : Slice Std.U32) : Result (Array Std.U8 32#usize) := do
  let rho := Array.repeat 32#usize 0#u8
  finish.seed_of_loop { start := 0#usize, «end» := 16#usize } opened rho

/-- [gyre::finish::DIGIT_VALUES]
    Source: 'gyre/src/finish.rs' -/
@[global_simps, irreducible] def _root_.gyre.finish.DIGIT_VALUES : Std.Usize := 308#usize

/-- [gyre::finish::digits]: loop body 0:
    Source: 'gyre/src/finish.rs' -/
@[rust_loop_body]
def _root_.gyre.finish.digits_loop.body
  (ready : circuit.Ready) (iter : core.ops.range.Range Std.Usize)
  (out : field.Shares) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × field.Shares)
    field.Shares)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    let i ← c % 5#usize
    let i1 ← 4#usize * i
    let place ← 1#u32 <<< i1
    let i2 ← c / 5#usize
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) out
        i2
    let v := ready.e
    let i4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v c
    let i5 ← mldsa.ring.sub i4 1#u32
    let i6 ← mldsa.ring.mul i5 place
    let i7 ← mldsa.ring.add i3 i6
    let i8 ← c / 5#usize
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
        out i8
    let v1 := index_mut_back i7
    ok (cont (iter1, v1))

/-- [gyre::finish::digits]: loop 0:
    Source: 'gyre/src/finish.rs' -/
@[rust_loop]
def _root_.gyre.finish.digits_loop
  (iter : core.ops.range.Range Std.Usize) (ready : circuit.Ready)
  (out : field.Shares) :
  Result field.Shares
  := do
  loop
    (fun (iter1, out1) => finish.digits_loop.body ready iter1 out1)
    (iter, out)

/-- [gyre::finish::digits]:
    Source: 'gyre/src/finish.rs' -/
def _root_.gyre.finish.digits (ready : circuit.Ready) : Result field.Shares := do
  let out ← field.Shares.zeros finish.DIGIT_VALUES
  finish.digits_loop { start := 0#usize, «end» := circuit.N2 } ready out

/-- [gyre::finish::public_vector]: loop body 0:
    Source: 'gyre/src/finish.rs' -/
@[rust_loop_body]
def _root_.gyre.finish.public_vector_loop.body
  (s2 : Slice Std.U32) (iter : core.ops.range.Range Std.Usize)
  (t : field.Shares) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × field.Shares)
    field.Shares)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done t)
  | some c =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) t c
    let i1 ← Slice.index_usize s2 c
    let i2 ← mldsa.ring.add i i1
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32) t
        c
    let v := index_mut_back i2
    ok (cont (iter1, v))

/-- [gyre::finish::public_vector]: loop 0:
    Source: 'gyre/src/finish.rs' -/
@[rust_loop]
def _root_.gyre.finish.public_vector_loop
  (iter : core.ops.range.Range Std.Usize) (s2 : Slice Std.U32)
  (t : field.Shares) :
  Result field.Shares
  := do
  loop
    (fun (iter1, t1) => finish.public_vector_loop.body s2 iter1 t1)
    (iter, t)

/-- [gyre::finish::public_vector]:
    Source: 'gyre/src/finish.rs' -/
def _root_.gyre.finish.public_vector
  (a : mldsa.ring.Matrix) (s1 : Slice Std.U32) (s2 : Slice Std.U32) :
  Result field.Shares
  := do
  let t ← circuit.apply a s1
  finish.public_vector_loop { start := 0#usize, «end» := circuit.N2 } s2 t

/-- [gyre::finish::mask]: loop body 0:
    Source: 'gyre/src/finish.rs' -/
@[rust_loop_body]
def _root_.gyre.finish.mask_loop.body
  (ready : circuit.Ready) (iter : core.ops.range.Range Std.Usize)
  (out : field.Shares) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × field.Shares)
    field.Shares)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some g =>
    let v := ready.m
    let i ← 2#usize * g
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v i
    let i2 ← mldsa.ring.add i1 288#u32
    let i3 ← 2#usize * g
    let i4 ← i3 + 1#usize
    let i5 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v i4
    let i6 ← mldsa.ring.add i5 288#u32
    let i7 ← mldsa.ring.mul i6 1024#u32
    let i8 ← mldsa.ring.add i2 i7
    let v1 ← alloc.vec.Vec.push out i8
    ok (cont (iter1, v1))

/-- [gyre::finish::mask]: loop 0:
    Source: 'gyre/src/finish.rs' -/
@[rust_loop]
def _root_.gyre.finish.mask_loop
  (iter : core.ops.range.Range Std.Usize) (ready : circuit.Ready)
  (out : field.Shares) :
  Result field.Shares
  := do
  loop
    (fun (iter1, out1) => finish.mask_loop.body ready iter1 out1)
    (iter, out)

/-- [gyre::finish::mask]:
    Source: 'gyre/src/finish.rs' -/
def _root_.gyre.finish.mask (ready : circuit.Ready) : Result field.Shares := do
  let i ← finish.MASK_VALUES
  let out ← field.Shares.with_room i
  let i1 ← finish.MASK_VALUES
  finish.mask_loop { start := 0#usize, «end» := i1 } ready out

/-- [gyre::finish::{gyre::finish::Doubt}::masks]:
    Source: 'gyre/src/finish.rs' -/
def _root_.gyre.finish.Doubt.masks
  (self : finish.Doubt) (ready : circuit.Ready) : Result field.Shares := do
  let b ← band.Band.opens self.band
  if b
  then
    let v := ready.m
    let s := alloc.vec.Vec.deref v
    let v1 := ready.m2
    let s1 := alloc.vec.Vec.deref v1
    band.Band.shares self.band s s1
  else field.Shares.zeros 0#usize

/-- [gyre::finish::responses]: loop body 1:
    Source: 'gyre/src/finish.rs' -/
@[rust_loop_body]
def _root_.gyre.finish.responses_loop0_loop0.body
  (ready : circuit.Ready) (i : Std.Usize) (cs : Array Std.U32 256#usize)
  (iter : core.ops.range.Range Std.Usize) (out : field.Shares) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × field.Shares)
    (circuit.Ready × field.Shares))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (ready, out))
  | some j =>
    if i < 5#usize
    then
      let v := ready.xi
      let i1 ← 256#usize * i
      let i2 ← i1 + j
      let i3 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v
          i2
      let i4 ← Array.index_usize cs j
      let i5 ← mldsa.ring.mul 8#u32 i4
      let i6 ← mldsa.ring.add i3 i5
      let v1 ← alloc.vec.Vec.push out i6
      ok (cont (iter1, v1))
    else
      let v := ready.x
      let i1 ← i - 5#usize
      let i2 ← 256#usize * i1
      let i3 ← i2 + j
      let i4 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v
          i3
      let i5 ← Array.index_usize cs j
      let i6 ← mldsa.ring.mul 16#u32 i5
      let i7 ← mldsa.ring.sub i4 i6
      let v1 ← alloc.vec.Vec.push out i7
      ok (cont (iter1, v1))

/-- [gyre::finish::responses]: loop 1:
    Source: 'gyre/src/finish.rs' -/
@[rust_loop]
def _root_.gyre.finish.responses_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (ready : circuit.Ready)
  (out : field.Shares) (i : Std.Usize) (cs : Array Std.U32 256#usize) :
  Result (circuit.Ready × field.Shares)
  := do
  loop
    (fun (iter1, out1) => finish.responses_loop0_loop0.body ready i cs iter1
      out1)
    (iter, out)

/-- [gyre::finish::responses]: loop body 0:
    Source: 'gyre/src/finish.rs' -/
@[rust_loop_body]
def _root_.gyre.finish.responses_loop0.body
  (share : Slice Std.U32) (challenge : finish.Challenge)
  (iter : core.ops.range.Range Std.Usize) (ready : circuit.Ready)
  (out : field.Shares) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × circuit.Ready ×
    field.Shares) field.Shares)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let s ← finish.element share i
    let cs ← mldsa.ring.product challenge.c s
    let cs1 ← mldsa.ring.intt cs
    let (ready1, out1) ←
      finish.responses_loop0_loop0 { start := 0#usize, «end» := 256#usize }
        ready out i cs1
    let _ ←
      Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes) s
    let _ ←
      Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes) cs1
    ok (cont (iter1, ready1, out1))

/-- [gyre::finish::responses]: loop 0:
    Source: 'gyre/src/finish.rs' -/
@[rust_loop]
def _root_.gyre.finish.responses_loop0
  (iter : core.ops.range.Range Std.Usize) (share : Slice Std.U32)
  (ready : circuit.Ready) (challenge : finish.Challenge) (out : field.Shares) :
  Result field.Shares
  := do
  loop
    (fun (iter1, ready1, out1) => finish.responses_loop0.body share challenge
      iter1 ready1 out1)
    (iter, ready, out)

/-- [gyre::finish::responses]:
    Source: 'gyre/src/finish.rs' -/
def _root_.gyre.finish.responses
  (share : Slice Std.U32) (ready : circuit.Ready)
  (challenge : finish.Challenge) :
  Result field.Shares
  := do
  let i ← finish.RESPONSE_VALUES
  let out ← field.Shares.with_room i
  finish.responses_loop0 { start := 0#usize, «end» := 11#usize } share ready
    challenge out

/-- [gyre::finish::{impl core::clone::Clone for gyre::finish::Key}::clone]:
    Source: 'gyre/src/finish.rs' -/
def _root_.gyre.finish.Key.Insts.CoreCloneClone.clone
  (self : finish.Key) : Result finish.Key := do
  let a ← core.array.CloneArray.clone core.clone.CloneU8 self.rho
  let v ← alloc.vec.CloneVec.clone core.clone.CloneU32 self.t
  let v1 ← alloc.vec.CloneVec.clone core.clone.CloneU8 self.encoded
  let pk ← mldsa.verify.PublicKey.Insts.CoreCloneClone.clone self.stock
  let a1 ←
    core.array.CloneArray.clone (core.clone.CloneArray 256#usize
      core.clone.CloneU32) self.low
  ok { rho := a, t := v, encoded := v1, stock := pk, low := a1 }

/-- Trait implementation: [gyre::finish::{impl core::clone::Clone for gyre::finish::Key}]
    Source: 'gyre/src/finish.rs' -/
@[reducible]
def _root_.gyre.finish.Key.Insts.CoreCloneClone : core.clone.Clone finish.Key := {
  clone := finish.Key.Insts.CoreCloneClone.clone
}

/-- [gyre::finish::{gyre::finish::Key}::rho]:
    Source: 'gyre/src/finish.rs' -/
def _root_.gyre.finish.Key.impl.rho
  (self : finish.Key) : Result (Array Std.U8 32#usize) := do
  ok self.rho

/-- [gyre::finish::{gyre::finish::Key}::t]:
    Source: 'gyre/src/finish.rs' -/
def _root_.gyre.finish.Key.impl.t (self : finish.Key) : Result (Slice Std.U32) := do
  ok (alloc.vec.Vec.deref self.t)

/-- [gyre::finish::{gyre::finish::Key}::encoded]:
    Source: 'gyre/src/finish.rs' -/
def _root_.gyre.finish.Key.impl.encoded (self : finish.Key) : Result (Slice Std.U8) := do
  ok (alloc.vec.Vec.deref self.encoded)

/-- [gyre::finish::{gyre::finish::Key}::stock]:
    Source: 'gyre/src/finish.rs' -/
def _root_.gyre.finish.Key.impl.stock
  (self : finish.Key) : Result mldsa.verify.PublicKey := do
  ok self.stock

/-- [gyre::finish::{gyre::finish::Key}::mu]:
    Source: 'gyre/src/finish.rs' -/
def _root_.gyre.finish.Key.mu
  (self : finish.Key) (context : Slice Std.U8) (message1 : Slice Std.U8) :
  Result (Option (Array Std.U8 64#usize))
  := do
  mldsa.hash.mu self.stock.tr context message1

/-- [gyre::finish::transformed]: loop body 0:
    Source: 'gyre/src/finish.rs' -/
@[rust_loop_body]
def _root_.gyre.finish.transformed_loop0.body
  (s1 : Slice Std.U32) (iter : core.ops.range.Range Std.Usize)
  (flat : field.Shares) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × field.Shares)
    field.Shares)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done flat)
  | some c =>
    let i ← Slice.index_usize s1 c
    let v ← alloc.vec.Vec.push flat i
    ok (cont (iter1, v))

/-- [gyre::finish::transformed]: loop 0:
    Source: 'gyre/src/finish.rs' -/
@[rust_loop]
def _root_.gyre.finish.transformed_loop0
  (iter : core.ops.range.Range Std.Usize) (s1 : Slice Std.U32)
  (flat : field.Shares) :
  Result field.Shares
  := do
  loop
    (fun (iter1, flat1) => finish.transformed_loop0.body s1 iter1 flat1)
    (iter, flat)

/-- [gyre::finish::transformed]: loop body 1:
    Source: 'gyre/src/finish.rs' -/
@[rust_loop_body]
def _root_.gyre.finish.transformed_loop1.body
  (v : alloc.vec.Vec Std.U32) (iter : core.ops.range.Range Std.Usize)
  (a_s1 : field.Shares) (flat : field.Shares) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × field.Shares ×
    field.Shares) field.Shares)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done flat)
  | some c =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v c
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) a_s1
        c
    let i2 ← mldsa.ring.sub i i1
    let v1 ← alloc.vec.Vec.push flat i2
    ok (cont (iter1, a_s1, v1))

/-- [gyre::finish::transformed]: loop 1:
    Source: 'gyre/src/finish.rs' -/
@[rust_loop]
def _root_.gyre.finish.transformed_loop1
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U32)
  (a_s1 : field.Shares) (flat : field.Shares) :
  Result field.Shares
  := do
  loop
    (fun (iter1, a_s11, flat1) => finish.transformed_loop1.body v iter1 a_s11
      flat1)
    (iter, a_s1, flat)

/-- [gyre::finish::transformed]: loop body 3:
    Source: 'gyre/src/finish.rs' -/
@[rust_loop_body]
def _root_.gyre.finish.transformed_loop2_loop0.body
  (i : Std.Usize) (p : Array Std.U32 256#usize)
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some j =>
    let i1 ← Array.index_usize p j
    let i2 ← 256#usize * i
    let i3 ← i2 + j
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32) v
        i3
    let v1 := index_mut_back i1
    ok (cont (iter1, v1))

/-- [gyre::finish::transformed]: loop 3:
    Source: 'gyre/src/finish.rs' -/
@[rust_loop]
def _root_.gyre.finish.transformed_loop2_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U32)
  (i : Std.Usize) (p : Array Std.U32 256#usize) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, v1) => finish.transformed_loop2_loop0.body i p iter1 v1)
    (iter, v)

/-- [gyre::finish::transformed]: loop body 2:
    Source: 'gyre/src/finish.rs' -/
@[rust_loop_body]
def _root_.gyre.finish.transformed_loop2.body
  (iter : core.ops.range.Range Std.Usize) (flat : field.Shares) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × field.Shares)
    field.Shares)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done flat)
  | some i =>
    let s := alloc.vec.Vec.deref flat
    let p ← finish.element s i
    let p1 ← mldsa.ring.ntt p
    let v ←
      finish.transformed_loop2_loop0 { start := 0#usize, «end» := 256#usize }
        flat i p1
    let _ ←
      Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes) p1
    ok (cont (iter1, v))

/-- [gyre::finish::transformed]: loop 2:
    Source: 'gyre/src/finish.rs' -/
@[rust_loop]
def _root_.gyre.finish.transformed_loop2
  (iter : core.ops.range.Range Std.Usize) (flat : field.Shares) :
  Result field.Shares
  := do
  loop
    (fun (iter1, flat1) => finish.transformed_loop2.body iter1 flat1)
    (iter, flat)

/-- [gyre::finish::transformed]:
    Source: 'gyre/src/finish.rs' -/
def _root_.gyre.finish.transformed
  (key : finish.Key) (s1 : Slice Std.U32) : Result field.Shares := do
  let a_s1 ← circuit.apply key.stock.a s1
  let i ← circuit.N1 + circuit.N2
  let flat ← field.Shares.with_room i
  let flat1 ←
    finish.transformed_loop0 { start := 0#usize, «end» := circuit.N1 } s1 flat
  let flat2 ←
    finish.transformed_loop1 { start := 0#usize, «end» := circuit.N2 } 
      key.t a_s1 flat1
  finish.transformed_loop2 { start := 0#usize, «end» := 11#usize } flat2

/-- [gyre::finish::{gyre::finish::Doubt}::goes_on]:
    Source: 'gyre/src/finish.rs' -/
def _root_.gyre.finish.Doubt.goes_on (self : finish.Doubt) : Result Bool := do
  band.Band.opens self.band

end gyre
