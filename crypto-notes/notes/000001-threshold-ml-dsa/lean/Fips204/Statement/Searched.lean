import Fips204.Statement.LatticesQuantum
import Fips204.Statement.Samplers
/-! # The search among challenges, beside the bound for quantum forgers

A forger without the key fixes a challenge c, and for each of t short responses z it computes w₁ from A z - c t₁ 2^d, then c~ and
SampleInBall of c~. A try takes two calls and wins if it gives c again. On basis states, t tries are q = 2 t calls in d = 2 layers,
so d q = 4 t. Such a win solves SelfTargetMSIS for any target. That a forger and its solver reach the chance `search t` is argued
here and not proved. The claim is the arithmetic that sets this chance beside `QuantumBoundSize`. -/
noncomputable section
namespace Fips204

/-- The chance that one of t independent tries meets a given challenge of ML-DSA-65. -/
def search (t : ℕ) : ℝ := 1 - (1 - 1 / ((challenges ml65.tau).card : ℝ)) ^ t
/-- **The arithmetic of the search.** The bound is never under the solvers' success p. At d q = 2^128 and 2^192 the search is at
least 24 bits over the terms 2^-124 and 2^-60 beside 2 P. From d q = 2^227 it is at least 1/2, and from d q = 2^230 at least 99/100.
So where p is at least the search, the bound is at least these. Both points lie inside the range M ≤ 2^240 of `QuantumBoundSize`. -/
def Searched : Prop :=
  (∀ G b q d h N p, 0 ≤ p → p ≤ quantumBound G b q d h N p) ∧
  (∀ dq : ℕ, (2 ^ 128 ≤ dq → 1 / 2 ^ 100 ≤ search (dq / 4)) ∧ (2 ^ 192 ≤ dq → 1 / 2 ^ 36 ≤ search (dq / 4)) ∧
    (2 ^ 227 ≤ dq → 1 / 2 ≤ search (dq / 4)) ∧ (2 ^ 230 ≤ dq → 99 / 100 ≤ search (dq / 4)) ∧ search (dq / 4) ≤ dq / 2 ^ 227) ∧
  ∀ G b q d h N p, search (d * q / 4) ≤ p → (2 ^ 227 ≤ d * q → 1 / 2 ≤ quantumBound G b q d h N p) ∧
    (2 ^ 230 ≤ d * q → 99 / 100 ≤ quantumBound G b q d h N p)
end Fips204
