import NistP.Scalar.CombTerm

/-!
# Combs with separate doublings: the exceptional sign patterns in closed form (definitions)

The theorems are in `CombPlain`.
-/
namespace NistP

/-- The numbers `P` with `a P ≡ b` modulo `n` whose ones lie inside `S`, with the bits `F` inverted.  One
candidate is tried for each multiple of `n` up to `a S`. -/
def patterns (n a S F : ℕ) (b : ℤ) : List ℕ :=
  ((List.range (a * S / n + 1)).map fun i => (b % n).toNat + i * n).filterMap fun v =>
    if v % a = 0 ∧ v / a &&& S = v / a then some (v / a ^^^ F) else none

/-- The signs at the bit positions `S` for which the sum over `S`, with the signs at `F` reversed, is a multiple
of `n`. -/
def signPatterns (n S F : ℕ) : List ℕ := patterns n 2 S F S

/-- The least odd `K` whose `L` signs are `P` at the bit positions `S`, if the top sign allows one. -/
def leastScalar (L S P : ℕ) : Option ℕ :=
  if S.testBit (L - 1) && !P.testBit (L - 1) then none else some (2 * (P % 2 ^ (L - 1)) + 1)

namespace Comb

/-- Sets of bit positions `S` with signs `P`: a scalar is exceptional exactly if it has the signs of one pair. -/
def traps (n : ℕ) (c : Comb) : List (ℕ × ℕ) :=
  (c.entries.flatMap fun M => (signPatterns n M 0).map (M, ·)) ++
  c.adds.flatMap fun (A, B) => (signPatterns n (A + B) B ++ signPatterns n (A + B) 0).map (A + B, ·)

/-- For each pair that an odd scalar below `n` meets, the least such scalar; there may be others unless
the set holds all bit positions. -/
def witnesses (n L : ℕ) (c : Comb) : List ℕ :=
  ((c.traps n).filterMap fun p => leastScalar L p.1 p.2).filter (· < n)

/-- Every pair that an odd scalar below `n` meets is on all `L` bit positions. -/
def onlyFull (n L : ℕ) (c : Comb) : Bool :=
  (c.traps n).all fun p => p.1 + 1 == 2 ^ L || (leastScalar L p.1 p.2).all (n ≤ ·)

end Comb
end NistP
