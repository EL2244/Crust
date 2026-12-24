import SeedEngine.Statement.Link

/-! # The engine on seeds: the moduli of ties

Ties may hold modulo several primes in one link. Each prime has sums of its own, bits for the numbers `N_t` and for the
quotients, and a bound on the slack. A dealer runs the sums of the moduli that its program names and proves them in one tree. This file holds
these sizes, the facts on them that the theorem asks for, and the two moduli in use: `q` from section 3 of
`proofs/seed-engine.md`, and 1021 from section 2 of `proofs/yedoma.md`. The modulus 1021 comes in two forms: for numbers
below `2²³`, and for numbers below `2¹⁰` with shorter quotients, as in section 10 of `specs/seed-engine.md`. -/
noncomputable section
namespace SeedEngine
open Finset

/-- The modulus of ML-DSA. -/
abbrev q : ℕ := 8380417

/-- A modulus `p` of ties: the number `n_ρ` of its sums, the bits of `N_t` with their weights, the bits that an honest dealer
inputs for a residue, the number of bits of a quotient, a bound on the size of the slack, and the number of bits of a number in
a tie: its weights total under `2 ^ bits`. All numbers stay below `2²³`, so a value above 23 allows no longer numbers. -/
structure Modulus where
  p : ℕ
  [pos : NeZero p]
  sums : ℕ
  nbits : ℕ
  weight : Fin nbits → ℕ
  preimage : ZMod p → Fin nbits → Bool
  kbits : ℕ
  bound : ℕ
  bits : ℕ := 23

attribute [instance] Modulus.pos

namespace Modulus

/-- The largest sum `Z` of a dealer, which has at most `2²⁰` numbers below `2 ^ bits` with factors below `p`. -/
def most (m : Modulus) : ℕ := 2 ^ 20 * ((m.p - 1) * (2 ^ m.bits - 1))

/-- The modulus is prime, the bits of an honest dealer give its residue, the true quotient fits its bits, and the slack lies
under the bound for all bits and notes. -/
structure Ok (m : Modulus) : Prop where
  prime : m.p.Prime
  onto : ∀ x, number m.weight (m.preimage x) = x.val
  fits : m.most / m.p + 1 < 2 ^ m.kbits
  under : ∀ Z ≤ m.most, ∀ e < m.p, ∀ N ≤ ∑ i, m.weight i, ∀ k < 2 ^ m.kbits, |slack m.p Z e N k| < m.bound

/-- The modulus `q` with `n` sums. Here `N_t` is `γ` of 23 bits, and an honest dealer inputs the larger preimage. -/
@[reducible] def large (n : ℕ) : Modulus :=
  ⟨q, n, 23, gammaWeight, fun x i => (min (x.val + x.val / 1023) (2 ^ 23 - 1)).testBit i, 43, (q + 1) * 2 ^ 43, 23⟩

/-- The modulus 1021 with `n` sums. Here `N_t` is the number on ten bits. -/
@[reducible] def small (n : ℕ) : Modulus :=
  ⟨1021, n, 10, fun i => 2 ^ i.val, fun x i => x.val.testBit i, 43, (1021 + 1) * 2 ^ 43, 23⟩

/-- The modulus 1021 with `n` sums, for numbers whose weights total under `2¹⁰`. Here `N_t` has ten bits and a quotient 31. -/
@[reducible] def short (n : ℕ) : Modulus :=
  ⟨1021, n, 10, fun i => 2 ^ i.val, fun x i => x.val.testBit i, 31, (1021 + 1) * 2 ^ 31, 10⟩
end Modulus

/-- **The modulus `q` meets the facts on sizes.** -/
def LargeFits : Prop := ∀ n, (Modulus.large n).Ok

/-- **The modulus 1021 meets them too,** and its slack lies under `2⁶⁶`. -/
def SmallFits : Prop := ∀ n, (Modulus.small n).Ok ∧ (Modulus.small n).bound ≤ 2 ^ 66

/-- **The modulus 1021 for short numbers meets them too,** with quotients of 31 bits, and its slack lies under `2⁴¹`. -/
def ShortFits : Prop := ∀ n, (Modulus.short n).Ok ∧ (Modulus.short n).bound ≤ 2 ^ 41

end SeedEngine
