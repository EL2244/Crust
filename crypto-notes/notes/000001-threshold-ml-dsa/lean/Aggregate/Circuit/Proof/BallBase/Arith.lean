import Mathlib

namespace Aggregate.Circuit.Rounds.Circ.Arith

def carry (b a : ℕ) : ℕ → Bool
  | 0 => b.testBit 0 && a.testBit 0
  | i + 1 => (b.testBit (i + 1) && a.testBit (i + 1)) || ((b.testBit (i + 1) ^^ a.testBit (i + 1)) && carry b a i)

theorem carry7 : ∀ b : Fin 256, ∀ a : Fin 64, carry b a 7 = decide (256 ≤ (b : ℕ) + a) := by decide +kernel

def borrow (d : ℕ) (acc : Bool) : ℕ → Bool
  | 0 => acc
  | i + 1 => borrow d acc i && !d.testBit i

def subVal (d : ℕ) (acc : Bool) : ℕ := ∑ i : Fin 7, if (d.testBit i ^^ borrow d acc i) then 2 ^ (i : ℕ) else 0

theorem subVal_eq : ∀ d : Fin 128, ∀ acc : Bool, subVal d acc = if acc then ((d : ℕ) + 127) % 128 else d := by
  decide +kernel

end Aggregate.Circuit.Rounds.Circ.Arith
