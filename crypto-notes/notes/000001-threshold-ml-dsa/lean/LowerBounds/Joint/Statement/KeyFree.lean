import LowerBounds.Joint.Statement.Shares

/-!
# Local nonces on a hidden key have no key-free proof

Statements only; `LowerBounds.Joint.Main` proves each claim.

Keep Shamir's sharing and locally drawn nonce pieces, and let any protocol, however strong, decide whether the response is
released. The claims treat one kind of proof: it simulates what `T - 1` parties see of a pass statistically, reading neither
the key nor `t`. This fits an opened `w` with `A` fixed. A simulator that reads `t`, as the standard's test on low bits needs,
and a reduction that receives hints from its problem are not covered. Take two signers. The coalition without the first sees the piece `y` of the second, and the coalition without the
second sees `y + c s`. Neither may depend on `s`, so the passes are invariant under shifting `c (s - s')` from one piece to
the other. Such shifts spread over the whole group, and a spread response misses the verifier's box.
-/

noncomputable section
open Finset

namespace LowerBounds.Joint

/-- One attempt, with the challenge and all common data fixed; these do not hold `t`, so a simulator meets the key in the
response and nowhere else. The key `a` has weight `key a` and moves the response by
`shift a` (this is `c s`). An outcome holds the pieces `x` and `y` of two signers, in a finite group `G` such as `ℤ_q^n`, and the
rest `r`, whose pieces sum to `rest r`. `pass a` weighs the outcomes that pass. It lies under a distribution in which `x` and
`y` are independent given the rest, and only responses in `box` pass. -/
structure LocalPair (G K R : Type) [AddCommGroup G] [Fintype G] [Fintype K] [Fintype R] where
  key : K → ℝ
  key_prob : IsProb key
  shift : K → G
  rest : R → G
  box : Finset G
  pass : K → G × G × R → ℝ
  pass_nonneg : ∀ a ω, 0 ≤ pass a ω
  indep : ∀ a, ∃ (m : R → ℝ) (κ α : R → G → ℝ), IsProb m ∧ (∀ r, IsProb (κ r) ∧ IsProb (α r)) ∧
    ∀ x y r, pass a (x, y, r) ≤ m r * (κ r x * α r y)
  short : ∀ a x y r, pass a (x, y, r) ≠ 0 → x + y + rest r + shift a ∈ box

namespace LocalPair
variable {G K R : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] [Fintype K] [Fintype R] (L : LocalPair G K R)
/-- The response. -/
def resp (a : K) (ω : G × G × R) : G := ω.1 + ω.2.1 + L.rest ω.2.2 + L.shift a
/-- The chance of a pass. -/
def rate : ℝ := ∑ a, L.key a * ∑ ω, L.pass a ω
/-- The squared Hellinger error of a simulator `S` that knows no key, for the coalition that sees the piece `see ω`, the
rest and the response. -/
def err (see : G × G × R → G) (S : G → R → G → ℝ) : ℝ :=
  ∑ a, L.key a * ∑ ω, (√(L.pass a ω) - √(S (see ω) ω.2.2 (L.resp a ω))) ^ 2
/-- The distribution of the sum of the shifts of `m` independent keys. -/
def walk : ℕ → G → ℝ
  | 0, d => if d = 0 then 1 else 0
  | m + 1, d => ∑ a, L.key a * walk m (d - L.shift a)
end LocalPair

/-- **No key-free proof.** If both coalitions are simulated with error at most `E`, then for every `m` the pass rate is at
most `18 m E` plus the size of the box times the chance that two sums of `m` shifts collide. As `m` grows that chance falls
towards one over the size of the group that differences of shifts generate, of which the box is a tiny part. The error counts relative to the
rate, since the simulator that outputs nothing has error equal to it. At ML-DSA-65 the box term is small from `m = 2^35` for a
unit challenge and from `2^41` for any, so the claim speaks for `E / rate` below about `2^(-39)` and `2^(-45)` at these `m`, and up to
`2^(-38)` and `2^(-43)` at the least `m` that makes the box term small. -/
def ClaimNoKeyFree : Prop :=
  ∀ {G K R : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] [Fintype K] [Fintype R] (L : LocalPair G K R)
    (S₁ S₂ : G → R → G → ℝ) (E : ℝ) (m : ℕ), L.err (·.1) S₁ ≤ E → L.err (·.2.1) S₂ ≤ E →
    L.rate ≤ 18 * m * E + L.box.card * ∑ d, L.walk m d ^ 2

/-- **The exact case.** If both simulations are exact, the pass rate is at most the size of the box over the size of the
group `Γ` that the differences of shifts generate. For a challenge that is a unit of `R_q` this group is all of `R_q^ℓ`, of
which the box of ML-DSA-65 is a fraction below `2^(-3838)`. -/
def ClaimNoKeyFreeExact : Prop :=
  ∀ {G K R : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] [Fintype K] [Fintype R] (L : LocalPair G K R)
    (S₁ S₂ : G → R → G → ℝ), (∀ a, 0 < L.key a) → L.err (·.1) S₁ = 0 → L.err (·.2.1) S₂ = 0 →
    L.rate * Nat.card (AddSubgroup.closure {d | ∃ a a', d = L.shift a - L.shift a'}) ≤ L.box.card

end LowerBounds.Joint
