-- Written by code/translate.sh from the crate mldsa. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Mldsa.Types
import Rust.Mldsa.Funs.Encode
import Rust.Mldsa.Funs.Hash
import Rust.Mldsa.Funs.Keccak
import Rust.Mldsa.Funs.Params
import Rust.Mldsa.Funs.Ring
import Rust.Mldsa.Funs.Round
import Rust.Mldsa.Funs.Sample
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace mldsa

/-- [mldsa::verify::{impl core::clone::Clone for mldsa::verify::PublicKey}::clone]:
    Source: 'common/mldsa/src/verify.rs' -/
def _root_.mldsa.verify.PublicKey.Insts.CoreCloneClone.clone
  (self : verify.PublicKey) : Result verify.PublicKey := do
  let s ← params.Set.Insts.CoreCloneClone.clone self.set
  let m ← ring.Matrix.Insts.CoreCloneClone.clone self.a
  let a ←
    core.array.CloneArray.clone (core.clone.CloneArray 256#usize
      core.clone.CloneU32) self.t1_hat
  let a1 ← core.array.CloneArray.clone core.clone.CloneU8 self.tr
  ok { set := s, a := m, t1_hat := a, tr := a1 }

/-- Trait implementation: [mldsa::verify::{impl core::clone::Clone for mldsa::verify::PublicKey}]
    Source: 'common/mldsa/src/verify.rs' -/
@[reducible]
def _root_.mldsa.verify.PublicKey.Insts.CoreCloneClone : core.clone.Clone verify.PublicKey
  := {
  clone := verify.PublicKey.Insts.CoreCloneClone.clone
}

/-- [mldsa::verify::shift_up]: loop body 0:
    Source: 'common/mldsa/src/verify.rs' -/
@[rust_loop_body]
def _root_.mldsa.verify.shift_up_loop.body
  (iter : core.ops.range.Range Std.Usize) (t : Array Std.U32 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U32
    256#usize)) (Array Std.U32 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done t)
  | some j =>
    let i ← Array.index_usize t j
    let i1 ← i * 8192#u32
    let a ← Array.update t j i1
    ok (cont (iter1, a))

/-- [mldsa::verify::shift_up]: loop 0:
    Source: 'common/mldsa/src/verify.rs' -/
@[rust_loop]
def _root_.mldsa.verify.shift_up_loop
  (iter : core.ops.range.Range Std.Usize) (t : Array Std.U32 256#usize) :
  Result (Array Std.U32 256#usize)
  := do
  loop
    (fun (iter1, t1) => verify.shift_up_loop.body iter1 t1)
    (iter, t)

/-- [mldsa::verify::shift_up]:
    Source: 'common/mldsa/src/verify.rs' -/
@[reducible]
def _root_.mldsa.verify.shift_up
  (t : Array Std.U32 256#usize) : Result (Array Std.U32 256#usize) := do
  verify.shift_up_loop { start := 0#usize, «end» := 256#usize } t

/-- [mldsa::verify::equal]: loop body 0:
    Source: 'common/mldsa/src/verify.rs' -/
@[rust_loop_body]
def _root_.mldsa.verify.equal_loop.body
  (a : Slice Std.U8) (b : Array Std.U8 64#usize)
  (iter : core.ops.range.Range Std.Usize) (same : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done same)
  | some i =>
    let i1 ← Slice.index_usize a i
    let i2 ← Array.index_usize b i
    if i1 != i2
    then ok (cont (iter1, false))
    else ok (cont (iter1, same))

/-- [mldsa::verify::equal]: loop 0:
    Source: 'common/mldsa/src/verify.rs' -/
@[rust_loop]
def _root_.mldsa.verify.equal_loop
  (iter : core.ops.range.Range Std.Usize) (a : Slice Std.U8)
  (b : Array Std.U8 64#usize) (same : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, same1) => verify.equal_loop.body a b iter1 same1)
    (iter, same)

/-- [mldsa::verify::equal]:
    Source: 'common/mldsa/src/verify.rs' -/
@[reducible]
def _root_.mldsa.verify.equal
  (a : Slice Std.U8) (b : Array Std.U8 64#usize) (n : Std.Usize) :
  Result Bool
  := do
  verify.equal_loop { start := 0#usize, «end» := n } a b true

/-- [mldsa::verify::equal_poly]: loop body 0:
    Source: 'common/mldsa/src/verify.rs' -/
@[rust_loop_body]
def _root_.mldsa.verify.equal_poly_loop.body
  (a : Array Std.U32 256#usize) (b : Array Std.U32 256#usize)
  (iter : core.ops.range.Range Std.Usize) (same : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done same)
  | some j =>
    let i ← Array.index_usize a j
    let i1 ← Array.index_usize b j
    if i != i1
    then ok (cont (iter1, false))
    else ok (cont (iter1, same))

/-- [mldsa::verify::equal_poly]: loop 0:
    Source: 'common/mldsa/src/verify.rs' -/
@[rust_loop]
def _root_.mldsa.verify.equal_poly_loop
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U32 256#usize)
  (b : Array Std.U32 256#usize) (same : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, same1) => verify.equal_poly_loop.body a b iter1 same1)
    (iter, same)

/-- [mldsa::verify::equal_poly]:
    Source: 'common/mldsa/src/verify.rs' -/
@[reducible]
def _root_.mldsa.verify.equal_poly
  (a : Array Std.U32 256#usize) (b : Array Std.U32 256#usize) :
  Result Bool
  := do
  verify.equal_poly_loop { start := 0#usize, «end» := 256#usize } a b true

/-- [mldsa::verify::reduced]: loop body 1:
    Source: 'common/mldsa/src/verify.rs' -/
@[rust_loop_body]
def _root_.mldsa.verify.reduced_loop0_loop0.body
  (v : Slice (Array Std.U32 256#usize)) (i : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (below : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done below)
  | some j =>
    let a ← Slice.index_usize v i
    let i1 ← Array.index_usize a j
    if i1 >= ring.Q
    then ok (cont (iter1, false))
    else ok (cont (iter1, below))

/-- [mldsa::verify::reduced]: loop 1:
    Source: 'common/mldsa/src/verify.rs' -/
@[rust_loop]
def _root_.mldsa.verify.reduced_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (v : Slice (Array Std.U32 256#usize))
  (below : Bool) (i : Std.Usize) :
  Result Bool
  := do
  loop
    (fun (iter1, below1) => verify.reduced_loop0_loop0.body v i iter1 below1)
    (iter, below)

/-- [mldsa::verify::reduced]: loop body 0:
    Source: 'common/mldsa/src/verify.rs' -/
@[rust_loop_body]
def _root_.mldsa.verify.reduced_loop0.body
  (v : Slice (Array Std.U32 256#usize)) (iter : core.ops.range.Range Std.Usize)
  (below : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done below)
  | some i =>
    let below1 ←
      verify.reduced_loop0_loop0 { start := 0#usize, «end» := 256#usize } v
        below i
    ok (cont (iter1, below1))

/-- [mldsa::verify::reduced]: loop 0:
    Source: 'common/mldsa/src/verify.rs' -/
@[rust_loop]
def _root_.mldsa.verify.reduced_loop0
  (iter : core.ops.range.Range Std.Usize) (v : Slice (Array Std.U32 256#usize))
  (below : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, below1) => verify.reduced_loop0.body v iter1 below1)
    (iter, below)

/-- [mldsa::verify::reduced]:
    Source: 'common/mldsa/src/verify.rs' -/
@[reducible]
def _root_.mldsa.verify.reduced
  (v : Slice (Array Std.U32 256#usize)) (n : Std.Usize) : Result Bool := do
  verify.reduced_loop0 { start := 0#usize, «end» := n } v true

/-- [mldsa::verify::{mldsa::verify::PublicKey}::expand]: loop body 0:
    Source: 'common/mldsa/src/verify.rs' -/
@[rust_loop_body]
def _root_.mldsa.verify.PublicKey.expand_loop.body
  (iter : core.ops.range.Range Std.Usize)
  (t : Array (Array Std.U32 256#usize) 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U32
    256#usize) 8#usize)) (Array (Array Std.U32 256#usize) 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done t)
  | some r =>
    let (a, index_mut_back) ← Array.index_mut_usize t r
    let a1 ← verify.shift_up a
    let a2 := index_mut_back a1
    ok (cont (iter1, a2))

/-- [mldsa::verify::{mldsa::verify::PublicKey}::expand]: loop 0:
    Source: 'common/mldsa/src/verify.rs' -/
@[rust_loop]
def _root_.mldsa.verify.PublicKey.expand_loop
  (iter : core.ops.range.Range Std.Usize)
  (t : Array (Array Std.U32 256#usize) 8#usize) :
  Result (Array (Array Std.U32 256#usize) 8#usize)
  := do
  loop
    (fun (iter1, t1) => verify.PublicKey.expand_loop.body iter1 t1)
    (iter, t)

/-- [mldsa::verify::{mldsa::verify::PublicKey}::expand]:
    Source: 'common/mldsa/src/verify.rs' -/
def _root_.mldsa.verify.PublicKey.expand
  (set : params.Set) (pk : Slice Std.U8) :
  Result (Option verify.PublicKey)
  := do
  let i := Slice.len pk
  let i1 ← params.Set.pk_len set
  if i != i1
  then ok none
  else
    let p ← params.Set.params set
    let a := Array.repeat 256#usize 0#u32
    let t := Array.repeat 8#usize a
    let (s, to_slice_mut_back) ← lift (Array.to_slice_mut t)
    let (rho, s1) ← encode.pk_decode set pk s
    let t1 := to_slice_mut_back s1
    let t2 ← verify.PublicKey.expand_loop { start := 0#usize, «end» := p.k } t1
    let (s2, to_slice_mut_back1) ← lift (Array.to_slice_mut t2)
    let s3 ← ring.vector_ntt s2 p.k
    let (a1, good) ← sample.try_expand_a set rho
    if good
    then
      let t3 := to_slice_mut_back1 s3
      let a2 ← hash.tr pk
      ok (some { set, a := a1, t1_hat := t3, tr := a2 })
    else ok none

/-- [mldsa::verify::{mldsa::verify::PublicKey}::with_matrix]: loop body 0:
    Source: 'common/mldsa/src/verify.rs' -/
@[rust_loop_body]
def _root_.mldsa.verify.PublicKey.with_matrix_loop.body
  (iter : core.ops.range.Range Std.Usize)
  (t : Array (Array Std.U32 256#usize) 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U32
    256#usize) 8#usize)) (Array (Array Std.U32 256#usize) 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done t)
  | some r =>
    let (a, index_mut_back) ← Array.index_mut_usize t r
    let a1 ← verify.shift_up a
    let a2 := index_mut_back a1
    ok (cont (iter1, a2))

/-- [mldsa::verify::{mldsa::verify::PublicKey}::with_matrix]: loop 0:
    Source: 'common/mldsa/src/verify.rs' -/
@[rust_loop]
def _root_.mldsa.verify.PublicKey.with_matrix_loop
  (iter : core.ops.range.Range Std.Usize)
  (t : Array (Array Std.U32 256#usize) 8#usize) :
  Result (Array (Array Std.U32 256#usize) 8#usize)
  := do
  loop
    (fun (iter1, t1) => verify.PublicKey.with_matrix_loop.body iter1 t1)
    (iter, t)

/-- [mldsa::verify::{mldsa::verify::PublicKey}::with_matrix]:
    Source: 'common/mldsa/src/verify.rs' -/
def _root_.mldsa.verify.PublicKey.with_matrix
  (set : params.Set) (pk : Slice Std.U8) (a : ring.Matrix)
  (tr : Array Std.U8 64#usize) :
  Result (Option verify.PublicKey)
  := do
  let p ← params.Set.params set
  let i := Slice.len pk
  let i1 ← params.Set.pk_len set
  if i != i1
  then ok none
  else
    if a.k != p.k
    then ok none
    else
      if a.l != p.l
      then ok none
      else
        let a1 := Array.repeat 256#usize 0#u32
        let t := Array.repeat 8#usize a1
        let (s, to_slice_mut_back) ← lift (Array.to_slice_mut t)
        let (_, s1) ← encode.pk_decode set pk s
        let t1 := to_slice_mut_back s1
        let t2 ←
          verify.PublicKey.with_matrix_loop { start := 0#usize, «end» := p.k }
            t1
        let (s2, to_slice_mut_back1) ← lift (Array.to_slice_mut t2)
        let s3 ← ring.vector_ntt s2 p.k
        let m ← ring.Matrix.Insts.CoreCloneClone.clone a
        let t3 := to_slice_mut_back1 s3
        ok (some { set, a := m, t1_hat := t3, tr })

/-- [mldsa::verify::{mldsa::verify::PublicKey}::estimate_for]: loop body 0:
    Source: 'common/mldsa/src/verify.rs' -/
@[rust_loop_body]
def _root_.mldsa.verify.PublicKey.estimate_for_loop0.body
  (z : Slice (Array Std.U32 256#usize)) (iter : core.ops.range.Range Std.Usize)
  (hat : Array (Array Std.U32 256#usize) 7#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U32
    256#usize) 7#usize)) (Array (Array Std.U32 256#usize) 7#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done hat)
  | some s =>
    let a ← Slice.index_usize z s
    let a1 ← Array.update hat s a
    ok (cont (iter1, a1))

/-- [mldsa::verify::{mldsa::verify::PublicKey}::estimate_for]: loop 0:
    Source: 'common/mldsa/src/verify.rs' -/
@[rust_loop]
def _root_.mldsa.verify.PublicKey.estimate_for_loop0
  (iter : core.ops.range.Range Std.Usize) (z : Slice (Array Std.U32 256#usize))
  (hat : Array (Array Std.U32 256#usize) 7#usize) :
  Result (Array (Array Std.U32 256#usize) 7#usize)
  := do
  loop
    (fun (iter1, hat1) => verify.PublicKey.estimate_for_loop0.body z iter1
      hat1)
    (iter, hat)

/-- [mldsa::verify::{mldsa::verify::PublicKey}::estimate_for]: loop body 1:
    Source: 'common/mldsa/src/verify.rs' -/
@[rust_loop_body]
def _root_.mldsa.verify.PublicKey.estimate_for_loop1.body
  (a : Array (Array Std.U32 256#usize) 8#usize) (c : Array Std.U32 256#usize)
  (iter : core.ops.range.Range Std.Usize) (w : Slice (Array Std.U32 256#usize))
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array Std.U32
    256#usize))) (Slice (Array Std.U32 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done w)
  | some r =>
    let (a1, index_mut_back) ← Slice.index_mut_usize w r
    let a2 ← Array.index_usize a r
    let a3 ← ring.sub_product a1 c a2
    let w1 := index_mut_back a3
    let (a4, index_mut_back1) ← Slice.index_mut_usize w1 r
    let a5 ← ring.intt a4
    let s := index_mut_back1 a5
    ok (cont (iter1, s))

/-- [mldsa::verify::{mldsa::verify::PublicKey}::estimate_for]: loop 1:
    Source: 'common/mldsa/src/verify.rs' -/
@[rust_loop]
def _root_.mldsa.verify.PublicKey.estimate_for_loop1
  (iter : core.ops.range.Range Std.Usize)
  (a : Array (Array Std.U32 256#usize) 8#usize)
  (w : Slice (Array Std.U32 256#usize)) (c : Array Std.U32 256#usize) :
  Result (Slice (Array Std.U32 256#usize))
  := do
  loop
    (fun (iter1, w1) => verify.PublicKey.estimate_for_loop1.body a c iter1 w1)
    (iter, w)

/-- [mldsa::verify::{mldsa::verify::PublicKey}::estimate_for]:
    Source: 'common/mldsa/src/verify.rs' -/
def _root_.mldsa.verify.PublicKey.estimate_for
  (self : verify.PublicKey) (c : Array Std.U32 256#usize)
  (z : Slice (Array Std.U32 256#usize)) (w : Slice (Array Std.U32 256#usize)) :
  Result (Slice (Array Std.U32 256#usize))
  := do
  let p ← params.Set.params self.set
  let c1 ← ring.ntt c
  let a := Array.repeat 256#usize 0#u32
  let hat := Array.repeat 7#usize a
  let hat1 ←
    verify.PublicKey.estimate_for_loop0 { start := 0#usize, «end» := p.l } z
      hat
  let (s, to_slice_mut_back) ← lift (Array.to_slice_mut hat1)
  let s1 ← ring.vector_ntt s p.l
  let hat2 := to_slice_mut_back s1
  let s2 ← lift (Array.to_slice hat2)
  let w1 ← ring.Matrix.times_ntt self.a s2 w
  verify.PublicKey.estimate_for_loop1 { start := 0#usize, «end» := p.k }
    self.t1_hat w1 c1

/-- [mldsa::verify::{mldsa::verify::PublicKey}::estimate]:
    Source: 'common/mldsa/src/verify.rs' -/
def _root_.mldsa.verify.PublicKey.estimate
  (self : verify.PublicKey) (c_tilde : Slice Std.U8)
  (z : Slice (Array Std.U32 256#usize)) (w : Slice (Array Std.U32 256#usize)) :
  Result (Slice (Array Std.U32 256#usize))
  := do
  let a ← sample.challenge self.set c_tilde
  verify.PublicKey.estimate_for self a z w

/-- [mldsa::verify::{mldsa::verify::PublicKey}::recompute_for]: loop body 0:
    Source: 'common/mldsa/src/verify.rs' -/
@[rust_loop_body]
def _root_.mldsa.verify.PublicKey.recompute_for_loop.body
  (s : params.Set) (h : Slice (Array Bool 256#usize))
  (iter : core.ops.range.Range Std.Usize)
  (w1 : Slice (Array Std.U32 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array Std.U32
    256#usize))) (Slice (Array Std.U32 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done w1)
  | some r =>
    let a ← Slice.index_usize h r
    let a1 ← Slice.index_usize w1 r
    let a2 ← round.use_hints s a a1
    let s1 ← Slice.update w1 r a2
    ok (cont (iter1, s1))

/-- [mldsa::verify::{mldsa::verify::PublicKey}::recompute_for]: loop 0:
    Source: 'common/mldsa/src/verify.rs' -/
@[rust_loop]
def _root_.mldsa.verify.PublicKey.recompute_for_loop
  (iter : core.ops.range.Range Std.Usize) (s : params.Set)
  (h : Slice (Array Bool 256#usize)) (w1 : Slice (Array Std.U32 256#usize)) :
  Result (Slice (Array Std.U32 256#usize))
  := do
  loop
    (fun (iter1, w11) => verify.PublicKey.recompute_for_loop.body s h iter1
      w11)
    (iter, w1)

/-- [mldsa::verify::{mldsa::verify::PublicKey}::recompute_for]:
    Source: 'common/mldsa/src/verify.rs' -/
def _root_.mldsa.verify.PublicKey.recompute_for
  (self : verify.PublicKey) (c : Array Std.U32 256#usize)
  (z : Slice (Array Std.U32 256#usize)) (h : Slice (Array Bool 256#usize))
  (w1 : Slice (Array Std.U32 256#usize)) :
  Result (Slice (Array Std.U32 256#usize))
  := do
  let w11 ← verify.PublicKey.estimate_for self c z w1
  let p ← params.Set.params self.set
  verify.PublicKey.recompute_for_loop { start := 0#usize, «end» := p.k }
    self.set h w11

/-- [mldsa::verify::{mldsa::verify::PublicKey}::recompute]:
    Source: 'common/mldsa/src/verify.rs' -/
def _root_.mldsa.verify.PublicKey.recompute
  (self : verify.PublicKey) (c_tilde : Slice Std.U8)
  (z : Slice (Array Std.U32 256#usize)) (h : Slice (Array Bool 256#usize))
  (w1 : Slice (Array Std.U32 256#usize)) :
  Result (Slice (Array Std.U32 256#usize))
  := do
  let a ← sample.challenge self.set c_tilde
  verify.PublicKey.recompute_for self a z h w1

/-- [mldsa::verify::{mldsa::verify::PublicKey}::check]:
    Source: 'common/mldsa/src/verify.rs' -/
def _root_.mldsa.verify.PublicKey.check
  (self : verify.PublicKey) (mu : Array Std.U8 64#usize)
  (c_tilde : Slice Std.U8) (z : Slice (Array Std.U32 256#usize))
  (h : Slice (Array Bool 256#usize)) :
  Result Bool
  := do
  let p ← params.Set.params self.set
  let a := Array.repeat 256#usize 0#u32
  let w1 := Array.repeat 8#usize a
  let (c, whole) ← sample.try_challenge self.set c_tilde
  let (s, to_slice_mut_back) ← lift (Array.to_slice_mut w1)
  let s1 ← verify.PublicKey.recompute_for self c z h s
  let w11 := to_slice_mut_back s1
  let s2 ← lift (Array.to_slice w11)
  let again ← hash.commitment_hash self.set mu s2
  if whole
  then
    let i ← ring.vector_norm z p.l
    let i1 ← p.gamma1 - p.beta
    if i < i1
    then verify.equal c_tilde again p.hash
    else ok false
  else ok false

/-- [mldsa::verify::{mldsa::verify::PublicKey}::verify_mu]:
    Source: 'common/mldsa/src/verify.rs' -/
def _root_.mldsa.verify.PublicKey.verify_mu
  (self : verify.PublicKey) (mu : Array Std.U8 64#usize) (sig : Slice Std.U8) :
  Result Bool
  := do
  let a := Array.repeat 256#usize 0#u32
  let z := Array.repeat 7#usize a
  let a1 := Array.repeat 256#usize false
  let h := Array.repeat 8#usize a1
  let (s, to_slice_mut_back) ← lift (Array.to_slice_mut z)
  let (s1, to_slice_mut_back1) ← lift (Array.to_slice_mut h)
  let (b, s2, s3) ← encode.sig_decode self.set sig s s1
  if b
  then
    let z1 := to_slice_mut_back s2
    let s4 ← lift (Array.to_slice z1)
    let h1 := to_slice_mut_back1 s3
    let s5 ← lift (Array.to_slice h1)
    verify.PublicKey.check self mu sig s4 s5
  else ok false

/-- [mldsa::verify::{mldsa::verify::PublicKey}::verify]:
    Source: 'common/mldsa/src/verify.rs' -/
def _root_.mldsa.verify.PublicKey.verify
  (self : verify.PublicKey) (ctx : Slice Std.U8) (message : Slice Std.U8)
  (sig : Slice Std.U8) :
  Result Bool
  := do
  let o ← hash.mu self.tr ctx message
  match o with
  | none => ok false
  | some mu => verify.PublicKey.verify_mu self mu sig

/-- [mldsa::verify::{mldsa::verify::PublicKey}::assemble_for]: loop body 0:
    Source: 'common/mldsa/src/verify.rs' -/
@[rust_loop_body]
def _root_.mldsa.verify.PublicKey.assemble_for_loop.body
  (s : params.Set) (w1 : Slice (Array Std.U32 256#usize))
  (w : Array (Array Std.U32 256#usize) 8#usize)
  (iter : core.ops.range.Range Std.Usize)
  (h : Array (Array Bool 256#usize) 8#usize) (reached : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Bool
    256#usize) 8#usize) × Bool) ((Array (Array Bool 256#usize) 8#usize) ×
    Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (h, reached))
  | some r =>
    let a ← Array.index_usize w r
    let a1 ← round.high_bits s a
    let a2 ← Slice.index_usize w1 r
    let a3 ← round.differences a1 a2
    let h1 ← Array.update h r a3
    let a4 ← Array.index_usize h1 r
    let a5 ← Array.index_usize w r
    let a6 ← round.use_hints s a4 a5
    let a7 ← Slice.index_usize w1 r
    let b ← verify.equal_poly a6 a7
    if b
    then ok (cont (iter1, h1, reached))
    else ok (cont (iter1, h1, false))

/-- [mldsa::verify::{mldsa::verify::PublicKey}::assemble_for]: loop 0:
    Source: 'common/mldsa/src/verify.rs' -/
@[rust_loop]
def _root_.mldsa.verify.PublicKey.assemble_for_loop
  (iter : core.ops.range.Range Std.Usize) (s : params.Set)
  (w1 : Slice (Array Std.U32 256#usize))
  (w : Array (Array Std.U32 256#usize) 8#usize)
  (h : Array (Array Bool 256#usize) 8#usize) (reached : Bool) :
  Result ((Array (Array Bool 256#usize) 8#usize) × Bool)
  := do
  loop
    (fun (iter1, h1, reached1) => verify.PublicKey.assemble_for_loop.body s w1
      w iter1 h1 reached1)
    (iter, h, reached)

/-- [mldsa::verify::{mldsa::verify::PublicKey}::assemble_for]:
    Source: 'common/mldsa/src/verify.rs' -/
def _root_.mldsa.verify.PublicKey.assemble_for
  (self : verify.PublicKey) (c : Array Std.U32 256#usize)
  (c_tilde : Slice Std.U8) (z : Slice (Array Std.U32 256#usize))
  (w1 : Slice (Array Std.U32 256#usize)) (sig : Slice Std.U8) :
  Result (Bool × (Slice Std.U8))
  := do
  let p ← params.Set.params self.set
  let i := Slice.len z
  if i < p.l
  then ok (false, sig)
  else
    let i1 := Slice.len w1
    if i1 < p.k
    then ok (false, sig)
    else
      let b ← verify.reduced z p.l
      if b
      then
        let a := Array.repeat 256#usize 0#u32
        let w := Array.repeat 8#usize a
        let (s, to_slice_mut_back) ← lift (Array.to_slice_mut w)
        let s1 ← verify.PublicKey.estimate_for self c z s
        let a1 := Array.repeat 256#usize false
        let h := Array.repeat 8#usize a1
        let w2 := to_slice_mut_back s1
        let (h1, reached) ←
          verify.PublicKey.assemble_for_loop { start := 0#usize, «end» := p.k }
            self.set w1 w2 h true
        if reached
        then
          let i2 ← ring.vector_norm z p.l
          let i3 ← p.gamma1 - p.beta
          if i2 < i3
          then
            let s2 ← lift (Array.to_slice h1)
            encode.sig_encode self.set c_tilde z s2 sig
          else ok (false, sig)
        else ok (false, sig)
      else ok (false, sig)

/-- [mldsa::verify::{mldsa::verify::PublicKey}::assemble]:
    Source: 'common/mldsa/src/verify.rs' -/
def _root_.mldsa.verify.PublicKey.assemble
  (self : verify.PublicKey) (c_tilde : Slice Std.U8)
  (z : Slice (Array Std.U32 256#usize)) (w1 : Slice (Array Std.U32 256#usize))
  (sig : Slice Std.U8) :
  Result (Bool × (Slice Std.U8))
  := do
  let i := Slice.len c_tilde
  let p ← params.Set.params self.set
  if i < p.hash
  then ok (false, sig)
  else
    let (c, whole) ← sample.try_challenge self.set c_tilde
    if whole
    then verify.PublicKey.assemble_for self c c_tilde z w1 sig
    else ok (false, sig)

/-- [mldsa::verify::verify_parts]:
    Source: 'common/mldsa/src/verify.rs' -/
def _root_.mldsa.verify.verify_parts
  (set : params.Set) (pk : Slice Std.U8) (a : Slice Std.U8) (b : Slice Std.U8)
  (c : Slice Std.U8) (d : Slice Std.U8) (sig : Slice Std.U8) :
  Result Bool
  := do
  let a1 := Array.repeat 256#usize 0#u32
  let z := Array.repeat 7#usize a1
  let a2 := Array.repeat 256#usize false
  let h := Array.repeat 8#usize a2
  let (s, to_slice_mut_back) ← lift (Array.to_slice_mut z)
  let (s1, to_slice_mut_back1) ← lift (Array.to_slice_mut h)
  let (b1, s2, s3) ← encode.sig_decode set sig s s1
  if b1
  then
    let o ← verify.PublicKey.expand set pk
    match o with
    | none => ok false
    | some key =>
      let x ← keccak.Xof.shake256
      let s4 ← lift (Array.to_slice key.tr)
      let x1 ← keccak.Xof.with x s4
      let x2 ← keccak.Xof.with x1 a
      let x3 ← keccak.Xof.with x2 b
      let x4 ← keccak.Xof.with x3 c
      let x5 ← keccak.Xof.with x4 d
      let mu ← keccak.Xof.digest64 x5
      let z1 := to_slice_mut_back s2
      let s5 ← lift (Array.to_slice z1)
      let h1 := to_slice_mut_back1 s3
      let s6 ← lift (Array.to_slice h1)
      verify.PublicKey.check key mu sig s5 s6
  else ok false

/-- [mldsa::verify::verify]:
    Source: 'common/mldsa/src/verify.rs' -/
def _root_.mldsa.verify.verify
  (set : params.Set) (pk : Slice Std.U8) (ctx : Slice Std.U8)
  (message : Slice Std.U8) (sig : Slice Std.U8) :
  Result Bool
  := do
  let i := Slice.len ctx
  if i <= 255#usize
  then
    let i1 := Slice.len ctx
    let i2 ← lift (UScalar.cast .U8 i1)
    let s ← lift (Array.to_slice (Array.make 2#usize [ 0#u8, i2 ]))
    let s1 ← lift (Array.to_slice (Std.Array.empty Std.U8))
    verify.verify_parts set pk s ctx s1 message sig
  else ok false

/-- [mldsa::verify::verify_hashed]:
    Source: 'common/mldsa/src/verify.rs' -/
def _root_.mldsa.verify.verify_hashed
  (set : params.Set) (pk : Slice Std.U8) (ctx : Slice Std.U8)
  (oid : Array Std.U8 11#usize) (digest : Slice Std.U8) (sig : Slice Std.U8) :
  Result Bool
  := do
  let i := Slice.len ctx
  if i <= 255#usize
  then
    let i1 := Slice.len ctx
    let i2 ← lift (UScalar.cast .U8 i1)
    let s ← lift (Array.to_slice (Array.make 2#usize [ 1#u8, i2 ]))
    let s1 ← lift (Array.to_slice oid)
    verify.verify_parts set pk s ctx s1 digest sig
  else ok false

/-- [mldsa::verify::verify_internal]:
    Source: 'common/mldsa/src/verify.rs' -/
def _root_.mldsa.verify.verify_internal
  (set : params.Set) (pk : Slice Std.U8) (formatted : Slice Std.U8)
  (sig : Slice Std.U8) :
  Result Bool
  := do
  let s ← lift (Array.to_slice (Std.Array.empty Std.U8))
  let s1 ← lift (Array.to_slice (Std.Array.empty Std.U8))
  let s2 ← lift (Array.to_slice (Std.Array.empty Std.U8))
  verify.verify_parts set pk s s1 s2 formatted sig

end mldsa
