import LowerBounds.Bytes.Spectral.Statement
/-! # The bound on responses inside a chain of games

A proof of a real design reaches, by its hops, a game in which the key part is hidden from an early view. There the measure of
the response may pass the shifted nonce by a factor `J`, the simulation may err by other amounts on its two sides, and the
code that forms the response may read some further bits, such as digests of `t` and `w`, which count as part of the message. The bound
implies Lemma 1(a) of `proofs/lower-bounds/signer-bytes-inside.md` at `a = p* - ξ₁` and `Ω = 2^(ℓ + ℓ₀ + 1)`, with `a + ξ₂` in place of
`p* + ξ₂`, and the rows are column (a) of its Table 1. An oracle in the view is cut to the finitely many points that the code can
read. That the games of Rime, unaided Moulin and Graupel have such a view with these constants, and that their hops lead
there, is Theorem 5 of that file and has no claim here. -/
noncomputable section
namespace LowerBounds.Bytes.Early
open Common Classical Finset Spectral
open scoped ENNReal
variable {V M G : Type} [AddCommGroup M] [AddCommGroup G]

/-- A game with an early view. The view holds the challenge, whose product is `act`. The key part `u` is drawn apart from the
view. Given both, `shown` is the measure of the response on an event that holds the pass, and `passed` is its part on the
pass. The measure lies under `J` times the shift by `act u` of a distribution `nonce` that reads no key part. A passing response lies in `outs`. -/
structure Game (V M G : Type) [AddCommGroup M] [AddCommGroup G] (J : ℝ≥0∞) where
  view : PMF V
  act : V → M →+ G
  nonce : V → PMF G
  shown : V → M → G → ℝ≥0∞
  passed : V → M → G → ℝ≥0∞
  outs : V → Finset G
  passed_le : ∀ v u z, passed v u z ≤ shown v u z
  shown_le : ∀ v u z, shown v u z ≤ J * nonce v (z - act v u)
  lands : ∀ v u z, passed v u z ≠ 0 → z ∈ outs v
variable {J : ℝ≥0∞} (X : Game V M G J) (χ : PMF M)
/-- The chance of a pass, for a key part drawn from `χ`. -/
def Game.rate : ℝ≥0∞ := mean X.view fun v => mean χ fun u => ∑' z, X.passed v u z
/-- The mean mass by which the shown measure passes the simulation. -/
def Game.over (sim : V → G → ℝ≥0∞) : ℝ≥0∞ := mean X.view fun v => mean χ fun u => ∑' z, (X.shown v u z - sim v z)
/-- The mean mass by which the simulation passes the shown measure. -/
def Game.under (sim : V → G → ℝ≥0∞) : ℝ≥0∞ := mean X.view fun v => mean χ fun u => ∑' z, (sim v z - X.shown v u z)

/-- **An early view.** Let `act` be one to one, let each set of outputs have at most `Ω` points, let the two errors be at most `ξ₁` and
`ξ₂`, and let the rate be at least `a + ξ₁`. Then `a^(2ν) ≤ J^ν Ω κ_ν (a + ξ₂)^ν` for each `ν ≥ 1`. -/
def Bound : Prop :=
  ∀ (V M G : Type) [AddCommGroup M] [AddCommGroup G] (J : ℝ≥0∞) (X : Game V M G J) (χ : PMF M) (sim : V → G → ℝ≥0∞)
    (a ξ₁ ξ₂ : ℝ≥0∞) (Ω ν : ℕ), J ≠ 0 → J ≠ ⊤ → ξ₁ ≠ ⊤ → ξ₂ ≠ ⊤ → (∀ v, Function.Injective (X.act v)) → (∀ v, #(X.outs v) ≤ Ω) →
    X.over χ sim ≤ ξ₁ → X.under χ sim ≤ ξ₂ → a + ξ₁ ≤ X.rate χ → 1 ≤ ν →
    a ^ (2 * ν) ≤ J ^ ν * (Ω * returns χ ν) * (a + ξ₂) ^ ν

/-- **The rows of three designs.** The key part is uniform on `[-4, 4]` in 1,280 coefficients and the challenge is not zero. A row
`(p, ξ₁, ξ₂, J, further, bytes)` gives the rate and the errors in parts of 10,000 and `J` in parts of 1,000. Then some set of outputs
has at least `2^(8 bytes + further + 1)` points, so a message beside `further` bits has at least `bytes` bytes
(`LowerBounds.Bytes.Exact.FewStrings`). The rows are for Rime at each `T` of `N` with `2 ≤ T ≤ N ≤ 5`, by `T` and then `N`, unaided Moulin at 17 and 128 signers,
and Graupel at 17 and 128 signers. -/
def Rows : Prop :=
  ∀ r ∈ ([(750, 0, 189, 1000, 0, 1021), (700, 0, 178, 1000, 0, 1019), (670, 0, 169, 1000, 0, 1017), (640, 0, 161, 1000, 0, 1015),
      (680, 0, 172, 1000, 0, 1017), (600, 0, 152, 1000, 0, 1013), (520, 0, 133, 1000, 0, 1007), (630, 0, 159, 1000, 0, 1014),
      (510, 0, 129, 1000, 0, 1007), (590, 0, 149, 1000, 0, 1012), (5380, 13, 74, 1058, 1156, 1038), (3220, 13, 67, 1062, 1156, 973),
      (4860, 9, 54, 1000, 512, 1112), (4210, 9, 54, 1000, 512, 1091)] : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)),
    ∀ (V : Type) (X : Game V (Vec 5 ℤ) (Vec 5 ℤ) (r.2.2.2.1 / 1000)) (sim : V → Vec 5 ℤ → ℝ≥0∞) (Ω : ℕ),
    (∀ v, ∃ c ≠ 0, ∀ u, X.act v u = scale c u) → (∀ v, #(X.outs v) ≤ Ω) → r.1 / 10000 ≤ X.rate (boxInt 5 (-4) 8) →
    X.over (boxInt 5 (-4) 8) sim ≤ r.2.1 / 10000 → X.under (boxInt 5 (-4) 8) sim ≤ r.2.2.1 / 10000 →
    2 ^ (8 * r.2.2.2.2.2 + r.2.2.2.2.1 + 1) ≤ Ω

end LowerBounds.Bytes.Early
