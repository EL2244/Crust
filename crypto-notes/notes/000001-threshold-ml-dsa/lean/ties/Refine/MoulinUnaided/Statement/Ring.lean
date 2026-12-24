import Refine.MoulinUnaided.Statement.Core
import Refine.MoulinUnaided.Statement.Wire
/-! # How the engine's integers and residues read as integers

A vector modulo a product of primes is kept as one row of least residues for each prime. -/
noncomputable section
namespace Refine.MoulinUnaided.Ring
open Aeneas Aeneas.Std Rust moulin_unaided moulin_mpc Finset
open ring.prime (Modulus)

deriving instance Inhabited for ring.prime.Prime, ring.prime.Modulus, ring.ntt.Ntt, ring.residues.Residues,
  ring.evals.Evals, ring.evals.Sums, moulin_core.pack.Vector

/-- A signed integer of 192 bits, low word first. -/
def big (x : ring.int192.I192) : ℤ :=
  Int.bmod ((x.val[0]!).val + 2 ^ 64 * (x.val[1]!).val + 2 ^ 128 * (x.val[2]!).val) (2 ^ 192)
/-- The list l holds the n integers x. -/
def Bigs (l : List ring.int192.I192) (n : ℕ) (x : ℕ → ℤ) : Prop := l.length = n ∧ ∀ i < n, big l[i]! = x i
def Ints {ty : IScalarTy} (l : List (IScalar ty)) (n : ℕ) (x : ℕ → ℤ) : Prop := l.length = n ∧ ∀ i < n, (l[i]!).val = x i

/-- The four primes, by their numbers. -/
def prime : ℕ → ℕ | 0 => 1125899906842033 | 1 => 17179869041 | 2 => 17179868977 | _ => 70368744176561
/-- The number of the first prime of a modulus, and the count of its primes. -/
def first : Modulus → ℕ | .Q1 | .Q2 => 0 | .Q3 | .Rest => 1
def count : Modulus → ℕ | .Q1 => 4 | .Q2 | .Rest => 3 | .Q3 => 2
def value (m : Modulus) : ℕ := ∏ g ∈ range (count m), prime (first m + g)

/-- r holds the n integers x modulo m. -/
structure Residues (r : ring.residues.Residues) (m : Modulus) (n : ℕ) (x : ℕ → ℤ) : Prop where
  modulus : r.modulus = m
  len : r.len.val = n
  rows : r.rows.val.length = count m * n
  holds : ∀ g < count m, ∀ i < n, ((r.rows.val[n * g + i]!).val : ℤ) = x i % prime (first m + g)

/-! ## Bytes -/
/-- n numbers of b bits each, low bits first. -/
def packed (b n : ℕ) (x : ℕ → ℤ) : Common.Bytes := Wire.pack b (List.ofFn fun i : Fin n => (x i).toNat)
/-- n integers modulo m: one vector of residues for each prime. -/
def residueBytes (m : Modulus) (n : ℕ) (x : ℕ → ℤ) : Common.Bytes :=
  (List.range (count m)).flatMap fun g => packed (Nat.size (prime (first m + g))) n fun i => x i % prime (first m + g)
end Refine.MoulinUnaided.Ring
