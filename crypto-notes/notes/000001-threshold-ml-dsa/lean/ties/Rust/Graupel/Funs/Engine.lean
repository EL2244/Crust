-- Written by code/translate.sh from the crate graupel. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Graupel.Types
import Rust.Graupel.Ext
import Rust.Graupel.Funs.Sharing
import Rust.Graupel.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace graupel

variable [X : Ext]

/-- [graupel::engine::NONCE]
    Source: 'graupel/core/src/engine.rs' -/
@[global_simps, irreducible]
def _root_.graupel.engine.NONCE : Result Std.Usize := 11#usize * graupel_fhe.kernel.ROW

/-- [graupel::engine::ciphertext_hash]:
    Source: 'graupel/core/src/engine.rs' -/
def _root_.graupel.engine.ciphertext_hash
  (ring : graupel_fhe.opening.Ring)
  (ciphertext : graupel_fhe.opening.Ciphertext) :
  Result (Array Std.U8 64#usize)
  := do
  let v ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes)) ciphertext.c0
  let s := alloc.vec.Vec.deref v
  let i ← graupel_fhe.opening.DEGREE
  let z ← graupel_fhe.opening.Ring.residues ring s i
  let v1 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes)) z
  let s1 := alloc.vec.Vec.deref v1
  let c0 ← sharing.write s1
  let v2 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) c0
  let s2 := alloc.vec.Vec.deref v2
  let v3 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes)) ciphertext.c1
  let s3 := alloc.vec.Vec.deref v3
  let i1 ← graupel_fhe.opening.DEGREE
  let z1 ← graupel_fhe.opening.Ring.residues ring s3 i1
  let v4 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes)) z1
  let s4 := alloc.vec.Vec.deref v4
  let z2 ← sharing.write s4
  let v5 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) z2
  let s5 := alloc.vec.Vec.deref v5
  hash.ciphertext s2 s5

/-- [graupel::engine::lock_hash]: loop body 0:
    Source: 'graupel/core/src/engine.rs' -/
@[rust_loop_body]
def _root_.graupel.engine.lock_hash_loop.body
  (ring : graupel_fhe.opening.Ring)
  (products : Array graupel_fhe.opening.Ciphertext 5#usize)
  (iter : core.ops.range.Range Std.Usize)
  (halves : Array (Array Std.U8 64#usize) 5#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U8
    64#usize) 5#usize)) (Array (Array Std.U8 64#usize) 5#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done halves)
  | some j =>
    let c ← Array.index_usize products j
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) c.c1
    let s := alloc.vec.Vec.deref v
    let i ← graupel_fhe.opening.DEGREE
    let z ← graupel_fhe.opening.Ring.residues ring s i
    let v1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) z
    let s1 := alloc.vec.Vec.deref v1
    let z1 ← sharing.write s1
    let v2 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) z1
    let s2 := alloc.vec.Vec.deref v2
    let a ← hash.ciphertext_half s2
    let a1 ← Array.update halves j a
    ok (cont (iter1, a1))

/-- [graupel::engine::lock_hash]: loop 0:
    Source: 'graupel/core/src/engine.rs' -/
@[rust_loop]
def _root_.graupel.engine.lock_hash_loop
  (iter : core.ops.range.Range Std.Usize) (ring : graupel_fhe.opening.Ring)
  (products : Array graupel_fhe.opening.Ciphertext 5#usize)
  (halves : Array (Array Std.U8 64#usize) 5#usize) :
  Result (Array (Array Std.U8 64#usize) 5#usize)
  := do
  loop
    (fun (iter1, halves1) => engine.lock_hash_loop.body ring products iter1
      halves1)
    (iter, halves)

/-- [graupel::engine::lock_hash]:
    Source: 'graupel/core/src/engine.rs' -/
def _root_.graupel.engine.lock_hash
  (ring : graupel_fhe.opening.Ring) (statistic : Array Std.U8 64#usize)
  (products : Array graupel_fhe.opening.Ciphertext 5#usize) :
  Result (Array Std.U8 64#usize)
  := do
  let a := Array.repeat 64#usize 0#u8
  let halves := Array.repeat 5#usize a
  let halves1 ←
    engine.lock_hash_loop
      { start := 0#usize, «end» := graupel_fhe.lock.LOCK_KEYS } ring products
      halves
  hash.lock_ciphertexts statistic halves1

/-- [graupel::engine::public_vectors]:
    Source: 'graupel/core/src/engine.rs' -/
def _root_.graupel.engine.public_vectors
  (id : Array Std.U8 48#usize) : Result (alloc.vec.Vec Std.U16) := do
  let i ← graupel_fhe.circuit.residues.DERIVED_ROWS
  hash.streams id graupel_fhe.circuit.residues.OUTPUTS
    graupel_fhe.circuit.residues.STEPS i

end graupel
