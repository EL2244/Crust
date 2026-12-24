-- Written by code/translate.sh from the crate graupel. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Graupel.Types
import Rust.Graupel.Ext
import Rust.Graupel.Funs.Gate
import Rust.Graupel.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace graupel

variable [X : Ext]

/-- [graupel::assembled::{graupel::assembled::Assembled<C>}::new]:
    Source: 'graupel/core/src/assembled.rs' -/
def _root_.graupel.assembled.Assembled.new
  {C : Type} (circuit : C) (lock1 : graupel_fhe.lock.Lock) :
  Result (assembled.Assembled C)
  := do
  let nr ← graupel_fhe.nonce.NonceReader.new
  let r ← graupel_fhe.opening.Ring.new
  ok { circuit, reader := nr, lock := lock1, ring := r }

/-- [graupel::assembled::{graupel::assembled::Assembled<C>}::circuit]:
    Source: 'graupel/core/src/assembled.rs' -/
def _root_.graupel.assembled.Assembled.impl.circuit
  {C : Type} (self : assembled.Assembled C) : Result C := do
  ok self.circuit

/-- [graupel::assembled::{impl graupel::engine::Engine<Clause0_Block, Clause0_Attempt> for graupel::assembled::Assembled<C>}::lock_products]:
    Source: 'graupel/core/src/assembled.rs' -/
def _root_.graupel.assembled.Assembled.Insts.GraupelEngineEngine.lock_products
  {C : Type} {Clause0_Block : Type} {Clause0_Attempt : Type} (CircuitInst :
  assembled.Circuit C Clause0_Block Clause0_Attempt)
  (self : assembled.Assembled C) (delta : graupel_fhe.opening.Ciphertext)
  (reject : graupel_fhe.opening.Ciphertext) (first : Bool) :
  Result (Array graupel_fhe.opening.Ciphertext 5#usize)
  := do
  graupel_fhe.lock.Lock.products self.lock delta reject first

/-- [graupel::assembled::{impl graupel::engine::Engine<Clause0_Block, Clause0_Attempt> for graupel::assembled::Assembled<C>}::reject_bit]:
    Source: 'graupel/core/src/assembled.rs' -/
def _root_.graupel.assembled.Assembled.Insts.GraupelEngineEngine.reject_bit
  {C : Type} {Clause0_Block : Type} {Clause0_Attempt : Type} (CircuitInst :
  assembled.Circuit C Clause0_Block Clause0_Attempt)
  (self : assembled.Assembled C) (attempt : Clause0_Attempt)
  (refused : Array Bool 32#usize) :
  Result graupel_fhe.opening.Ciphertext
  := do
  CircuitInst.reject_bit self.circuit attempt refused

/-- [graupel::assembled::{impl graupel::engine::Engine<Clause0_Block, Clause0_Attempt> for graupel::assembled::Assembled<C>}::statistic]:
    Source: 'graupel/core/src/assembled.rs' -/
def _root_.graupel.assembled.Assembled.Insts.GraupelEngineEngine.statistic
  {C : Type} {Clause0_Block : Type} {Clause0_Attempt : Type} (CircuitInst :
  assembled.Circuit C Clause0_Block Clause0_Attempt)
  (self : assembled.Assembled C) (attempt : Clause0_Attempt)
  (c : Array Std.I64 256#usize) (e : Array Std.I64 128#usize) :
  Result graupel_fhe.opening.Ciphertext
  := do
  let v ← CircuitInst.statistic self.circuit attempt c e
  let i ← graupel_fhe.generator.MASK_OFFSET + gate.EXPONENTIAL_OFFSET
  let i1 ← gate.P4
  let i2 ← i % i1
  let i3 ← gate.P4
  graupel_fhe.opening.Ring.add_constant self.ring v i2 i3

/-- [graupel::assembled::{impl graupel::engine::Engine<Clause0_Block, Clause0_Attempt> for graupel::assembled::Assembled<C>}::attempt]:
    Source: 'graupel/core/src/assembled.rs' -/
def _root_.graupel.assembled.Assembled.Insts.GraupelEngineEngine.attempt
  {C : Type} {Clause0_Block : Type} {Clause0_Attempt : Type} (CircuitInst :
  assembled.Circuit C Clause0_Block Clause0_Attempt)
  (self : assembled.Assembled C) (block : Clause0_Block) (k : Std.Usize) :
  Result (Clause0_Attempt × Clause0_Block)
  := do
  CircuitInst.attempt self.circuit block k

/-- [graupel::assembled::{impl graupel::engine::Engine<Clause0_Block, Clause0_Attempt> for graupel::assembled::Assembled<C>}::nonce_shares]:
    Source: 'graupel/core/src/assembled.rs' -/
def _root_.graupel.assembled.Assembled.Insts.GraupelEngineEngine.nonce_shares
  {C : Type} {Clause0_Block : Type} {Clause0_Attempt : Type} (CircuitInst :
  assembled.Circuit C Clause0_Block Clause0_Attempt)
  (self : assembled.Assembled C) (block : Clause0_Block)
  (share : Slice Std.U32) (first : Bool) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U128))
  := do
  let s ← CircuitInst.nonces self.circuit block
  let z ← graupel_fhe.nonce.NonceReader.shares self.reader s share first
  let v ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes)) z
  let s1 := alloc.vec.Vec.deref v
  graupel_fhe.opening.Ring.residue_fractions self.ring s1

/-- [graupel::assembled::{impl graupel::engine::Engine<Clause0_Block, Clause0_Attempt> for graupel::assembled::Assembled<C>}::digest]:
    Source: 'graupel/core/src/assembled.rs' -/
def _root_.graupel.assembled.Assembled.Insts.GraupelEngineEngine.digest
  {C : Type} {Clause0_Block : Type} {Clause0_Attempt : Type} (CircuitInst :
  assembled.Circuit C Clause0_Block Clause0_Attempt)
  (self : assembled.Assembled C) (block : Clause0_Block) :
  Result (Array Std.U8 64#usize)
  := do
  CircuitInst.digest self.circuit block

/-- [graupel::assembled::{impl graupel::engine::Engine<Clause0_Block, Clause0_Attempt> for graupel::assembled::Assembled<C>}::bounds]:
    Source: 'graupel/core/src/assembled.rs' -/
def _root_.graupel.assembled.Assembled.Insts.GraupelEngineEngine.bounds
  {C : Type} {Clause0_Block : Type} {Clause0_Attempt : Type} (CircuitInst :
  assembled.Circuit C Clause0_Block Clause0_Attempt)
  (self : assembled.Assembled C) (block : Clause0_Block) :
  Result (alloc.vec.Vec Std.U8)
  := do
  CircuitInst.bounds self.circuit block

/-- [graupel::assembled::{impl graupel::engine::Engine<Clause0_Block, Clause0_Attempt> for graupel::assembled::Assembled<C>}::evaluate]:
    Source: 'graupel/core/src/assembled.rs' -/
def _root_.graupel.assembled.Assembled.Insts.GraupelEngineEngine.evaluate
  {C : Type} {Clause0_Block : Type} {Clause0_Attempt : Type} (CircuitInst :
  assembled.Circuit C Clause0_Block Clause0_Attempt)
  (self : assembled.Assembled C) (vectors : Slice Std.U16) :
  Result Clause0_Block
  := do
  CircuitInst.evaluate self.circuit vectors

/-- Trait implementation: [graupel::assembled::{impl graupel::engine::Engine<Clause0_Block, Clause0_Attempt> for graupel::assembled::Assembled<C>}]
    Source: 'graupel/core/src/assembled.rs' -/
@[reducible]
def _root_.graupel.assembled.Assembled.Insts.GraupelEngineEngine {C : Type} {Clause0_Block :
  Type} {Clause0_Attempt : Type} (CircuitInst : assembled.Circuit C
  Clause0_Block Clause0_Attempt) : engine.Engine (assembled.Assembled C)
  Clause0_Block Clause0_Attempt := {
  evaluate := assembled.Assembled.Insts.GraupelEngineEngine.evaluate
    CircuitInst
  bounds := assembled.Assembled.Insts.GraupelEngineEngine.bounds CircuitInst
  digest := assembled.Assembled.Insts.GraupelEngineEngine.digest CircuitInst
  nonce_shares := assembled.Assembled.Insts.GraupelEngineEngine.nonce_shares
    CircuitInst
  attempt := assembled.Assembled.Insts.GraupelEngineEngine.attempt CircuitInst
  statistic := assembled.Assembled.Insts.GraupelEngineEngine.statistic
    CircuitInst
  reject_bit := assembled.Assembled.Insts.GraupelEngineEngine.reject_bit
    CircuitInst
  lock_products := assembled.Assembled.Insts.GraupelEngineEngine.lock_products
    CircuitInst
}

end graupel
