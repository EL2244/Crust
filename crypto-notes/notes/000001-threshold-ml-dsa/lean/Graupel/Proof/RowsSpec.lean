import Graupel.Proof.SignSpec
import Graupel.Proof.WeightsSpec
import Graupel.Statement.Circuit.PrimeFactor
open Common
noncomputable section
namespace Graupel.Proof.Rows
open Classical Finset Function
open Graupel (chance)
open Graupel (RQ)
open Graupel.RingOk (X zeta7 zeta11)
open Graupel.Proof.Sign (Engine Premises printed)

def Ring : Prop := Bijective RingSk.element ∧ Module.finrank ℤ RingSk = 61440 ∧
  (∀ v, RingSk.element v = ∑ a, RingSk.zeta5 ^ 2 ^ a.val * RingSk.ofOk (RingOk.element (v a))) ∧ (∀ y, RingSk.element (fun _ => -y) = RingSk.ofOk (RingOk.element y)) ∧
  ∀ (Q : ℕ) v v', RingSk.reduce Q (RingSk.element v) = RingSk.reduce Q (RingSk.element v') ↔ ∀ a k, v a k ≡ v' a k [ZMOD Q]
def Primes : Prop := chainPrimes.length = 34 ∧ chainPrimes.Nodup ∧ (∀ p ∈ chainPrimes, p.Prime ∧ p % 197120 = 1) ∧ (chainPrimes.take 6).prod = Q
def size (v : Parts) : ℝ := √(∑ a, ∑ k, (v a k : ℝ) ^ 2)

def Slots : Prop := (IsField FieldP2 ∧ (∀ a b, FieldP2.toSlot (a * b) = (FieldP2.toSlot a).times (FieldP2.toSlot b)) ∧ IsPrimitiveRoot fieldW 197120 ∧ fieldPsi = ⟨0, 463⟩) ∧
  (∀ j t, ∃ φ : RingSk →+* FieldP2, φ tp = 0 ∧ ∀ v, slotValue j t v = φ (RingSk.element v)) ∧ (∀ S, Surjective fun v => seedOf (S, v)) ∧
  (∀ x x', seedOf x = seedOf x' ↔ ∀ b, tp ∣ RingSk.element (x.2 b) - RingSk.element (x'.2 b)) ∧ (∀ a < 256, ∃! y : Fin 32 × Fin 8, slotPlace y.1 y.2 = a) ∧
  ∀ o t g, slotPlace o (t + g) = 128 * (slotPlace o t / 128) + (slotPlace o t + 16 * g.val) % 128
def Near (s ε : ℝ) : Prop := ∀ E, chance ((skSecrets s).map seedOf) E ≤ chance (unif GeneratorSeed) E + .ofReal ε
def One : Prop := Near 284.3 (2 ^ (-1480 : ℝ)) ∧ Near 284.3 printed.eK

def _root_.Graupel.RowKind.move : RowKind → Option Automorphism | RowKind.moved m => some m | _ => none
def Bits (Q : ℕ) (a b : ℝ) : Prop := 2 ^ a < (Q : ℝ) ∧ (Q : ℝ) < 2 ^ b

inductive Name | S | w | s | γ | S2 | D
def _root_.Graupel.RowKind.target : RowKind → Name | RowKind.seed _ => .w | RowKind.sbar _ => .s | RowKind.gamma => .γ | _ => .S
end Graupel.Proof.Rows
