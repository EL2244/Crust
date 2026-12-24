import Common.Dist
/-! # Packed responses: moduli, lanes and points

Section 1 of proofs/packed-responses.md. The type P holds the members of the universe, either all holders or the signer set.
Each set U of f members has a seed, which all members outside U hold. A vector modulo p₁ is cut into bundles of k places, and
a bundle travels as one value of a polynomial that takes the k places at k public points, the lanes. -/
noncomputable section
namespace PackedResponses
open Classical Finset Function Polynomial Common

/-- The numbers of a row: the bound f on corrupt holders, the number k = T_O - f of lanes, the moduli, the denominator D of
all shares, the holders' numbers and the lanes. -/
structure Row (P : Type) where
  (f k p₁ p₂ D : ℕ) (prime : p₁.Prime) (pos : p₂ ≠ 0) (num : P → ZMod p₁) (lane : Fin k → ZMod p₁)
variable {P : Type} [Fintype P] {n : ℕ}
instance (ρ : Row P) : Fact ρ.p₁.Prime := ⟨ρ.prime⟩
instance (ρ : Row P) : NeZero ρ.p₂ := ⟨ρ.pos⟩
/-- The conditions of section 1 on moduli, lanes and the least size of the universe. No claim needs p₁ < 2^16. -/
structure Row.Fits (ρ : Row P) : Prop where
  coprime : ρ.p₁.Coprime ρ.p₂
  range : 2 * (524288 - 196) - 1 ≤ ρ.p₁ * ρ.p₂
  denominator : ρ.D.Coprime (ρ.p₁ * ρ.p₂)
  apart : Injective (Sum.elim ρ.num ρ.lane)
  lanes : 0 < ρ.k
  members : ρ.f + 2 ≤ Fintype.card P

/-- Entry i of a list of values, and 0 past its end. -/
def entry {S : Type} [Zero S] (v : Fin n → S) (i : ℕ) : S := if h : i < n then v ⟨i, h⟩ else 0
/-- An integer vector modulo p. -/
def res (p : ℕ) (v : Vec n ℤ) : Vec n (ZMod p) := fun ι => v ι

namespace Row
variable (ρ : Row P)
/-- The sets of f members. -/
abbrev Sets := {U : Finset P // #U = ρ.f}
/-- Vectors modulo p₁ and modulo p₂. -/
abbrev Low := Vec 5 (ZMod ρ.p₁)
abbrev High := Vec 5 (ZMod ρ.p₂)
/-- A point has one value for each bundle: ⌈1280 / k⌉ values modulo p₁. -/
abbrev Point := Fin ((1279 + ρ.k) / ρ.k) → ZMod ρ.p₁
/-- The rational vector v / D modulo p. -/
def frac (p : ℕ) (v : Vec 5 ℤ) : Vec 5 (ZMod p) := fun ι => v ι * (ρ.D : ZMod p)⁻¹
/-- The Lagrange polynomial ℓ_s of the lanes. -/
def ell (s : Fin ρ.k) : (ZMod ρ.p₁)[X] := Lagrange.basis univ ρ.lane s
/-- The polynomial φ^s_U of degree f, with the value 1 at lane s and zeros on U. -/
def phi (s : Fin ρ.k) (U : ρ.Sets) : (ZMod ρ.p₁)[X] := ∏ u ∈ U.1, Lagrange.basisDivisor (ρ.lane s) (ρ.num u)
/-- The point Z_t(l) of holder l for the vectors a_U. It reads the sets that miss l alone. If k does not divide 1,280, the
last bundle is filled with zeros, as in proofs/packed-responses.md. -/
def point (a : ρ.Sets → ρ.Low) (l : P) : ρ.Point := fun t =>
  ∑ s, (ρ.ell s).eval (ρ.num l) * ∑ U with l ∉ U.1, (ρ.phi s U).eval (ρ.num l) * entry (a U) (t * ρ.k + s)
/-- The coordinator reads the lanes off the points of the set O. Place ι has the bundle ⌊ι / k⌋ and the lane ι mod k. -/
def lanes (O : Finset P) (Z : P → ρ.Point) : ρ.Low := fun ι =>
  (Lagrange.interpolate O ρ.num fun l => entry (Z l) (ι / ρ.k)).eval (entry ρ.lane (ι % ρ.k))
/-- The integer vector with these residues, centred modulo p₁ p₂. -/
def join (h : ρ.p₁.Coprime ρ.p₂) (a : ρ.Low) (b : ρ.High) : Vec 5 ℤ := fun ι =>
  ((ZMod.chineseRemainder h).symm (a ι, b ι)).valMinAbs
end Row

/-- **Points.** The points of a bundle lie on a polynomial of degree at most T_O - 1 whose value at lane s is the sum over U of
the place t k + s of a_U. So any T_O points give the sum of all a_U. -/
def Packs : Prop := ∀ (P : Type) [Fintype P] (ρ : Row P), ρ.Fits → ∀ a : ρ.Sets → ρ.Low,
  (∀ t, ∃ Z : (ZMod ρ.p₁)[X], Z.degree < (ρ.f + ρ.k : ℕ) ∧ (∀ l, Z.eval (ρ.num l) = ρ.point a l t) ∧
    ∀ s, Z.eval (ρ.lane s) = ∑ U, entry (a U) (t * ρ.k + s)) ∧
  ∀ O : Finset P, #O = ρ.f + ρ.k → ρ.lanes O (ρ.point a) = ∑ U, a U
/-- **Moduli.** The pairs (33091; 35) and (30403; 37), and the pair of the toy in section 5 of proofs/packed-responses.md, have a prime p₁ under 2^16, prime to p₂, and a
product of at least 1,048,183. -/
def Moduli : Prop := ∀ p ∈ [(33091, 35), (30403, 37), ((53831, 23) : ℕ × ℕ)],
  p.1.Prime ∧ p.1 < 2 ^ 16 ∧ p.1.Coprime p.2 ∧ 2 * (524288 - 196) - 1 ≤ p.1 * p.2
end PackedResponses
