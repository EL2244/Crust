import Glaze.Vole.Statement.Check
import Glaze.Samples.Statement
/-! # The relation at degree 19 (Table 1 and Lemma P1)

The witness has the places of Table 1, and each law is a polynomial modulo `P` that must vanish. The laws here are our reading of Table 1 of
proofs/glaze-vole.md and of Table 8 of proofs/glaze.md. The public values are free within their
ranges: the ends of the shells are any tables up to 24,200. That the shifted tables are those of Glaze's shells, the norm of the rounded matrix, the chance of
an honest failure, and what Glaze's
Lemmas 3 and 4 make of these facts are left to proofs/glaze-vole.md. The share of `E` has no range, so the clause on the score binds only once `E` is fixed
before the toss, which is Lemma P7. -/
noncomputable section
namespace Glaze.Vole.Relation
open Finset MvPolynomial
open Glaze.Samples (P)

/-- The places: 786 for an attempt before the toss, 385 for `κ` and 40 at the call. -/
inductive Leaf | a (t : Fin 257) (i : Fin 3) | index (s : Fin 2) (i : Fin 5) | coin | link (j : Fin 4) deriving DecidableEq, Fintype
inductive Key | head (i : Fin 4) | tail (t : Fin 127) (i : Fin 3) deriving DecidableEq, Fintype
inductive Late | norm (i : Fin 4) | low (i : Fin 3) | high (i : Fin 3) | pad (i : Fin 4) | rest (i : Fin 4) | room (i : Fin 4) | n₀ (i : Fin 5) | n₁ (i : Fin 5) | slack (i : Fin 8)
  deriving DecidableEq, Fintype
abbrev Place := Leaf ⊕ Key ⊕ Late
/-- The least value and the radix of a digit. The shares of `E` and `μ` have no range. -/
def radix : Place → Option (ℤ × ℕ)
  | .inl (.a ..) => some (-9, 19) | .inl (.index ..) => some (0, 2) | .inl _ => none
  | .inr (.inl (.head i)) => some (0, if i = 3 then 2 else 19)
  | .inr (.inl (.tail _ i)) => some (if i = 2 then (-4, 9) else (-5, 11))
  | .inr (.inr (.n₀ _)) | .inr (.inr (.n₁ _)) => some (-9, 19)
  | .inr (.inr (.slack i)) => some (if i = 7 then (-2, 5) else (-9, 19))
  | .inr (.inr _) => some (0, 19)

/-- The statement: challenge, rounded matrix, the shifted tables of ends, `B` on the scale, `m₀`, `B²/2` in units, score, and the factors and shares of the link. -/
structure Public where
  (c : Fin 256 → ℤ) (O : Fin 257 → Fin 257 → ℤ) (lo hi : Fin 32 → Fin 32 → ℤ) (b m₀ half o : ℤ) (lam ℓ : Fin 4 → ℤ)
/-- Glaze's unit of scores, and the scale `S`. -/
def unit : ℝ := Real.log 2 / (3 * 2 ^ 37)
def scale (x : Public) : ℝ := 6 * 19 ^ 5 / (x.m₀ * Real.log 2)
/-- At most 60 signs, an operator norm up to `1.016 · 2¹⁴`, `b ≤ 56,000` and `m₀ ≤ 62`, its value at `B = 0.16`, and `half` within one unit of `B²/2` for `B = b/S`. -/
structure Public.Ranged (x : Public) : Prop where
  c : (∀ k, |x.c k| ≤ 1) ∧ ∑ k, |x.c k| ≤ 60
  O : ∀ a : Fin 257 → ℤ, 1000 ^ 2 * ∑ i, (∑ t, x.O i t * a t) ^ 2 ≤ (1016 * 2 ^ 14) ^ 2 * ∑ t, a t ^ 2
  ends : ∀ j j', 0 ≤ x.lo j j' ∧ x.lo j j' ≤ 24200 ∧ 0 ≤ x.hi j j' ∧ x.hi j j' ≤ 24200
  b : 0 ≤ x.b ∧ x.b ≤ 56000
  m₀ : 1 ≤ x.m₀ ∧ x.m₀ ≤ 62
  half : |x.half * unit - (x.b / scale x) ^ 2 / 2| ≤ unit

section Values
variable {R : Type} [CommRing R] (x : Public) (w : Place → R)
def late {n : ℕ} (p : Fin n → Late) : R := ∑ i, 19 ^ i.val * w (.inr (.inr (p i)))
def a (t : Fin 257) : R := ∑ i, 19 ^ i.val * w (.inl (.a t i))
/-- Coefficient `n` of the self-adjoint `κ`. -/
def kappa (n : ℕ) : R := let tail (t : ℕ) : R := ∑ i : Fin 3, 11 ^ i.val * w (.inr (.inl (.tail (Fin.ofNat _ t) i)))
  if n = 0 then ∑ i : Fin 4, 19 ^ i.val * w (.inr (.inl (.head i))) else if n < 128 then tail (n - 1) else if n = 128 then 0 else -tail (255 - n)
/-- The vector `k = (κ c, ς)`. -/
def key : Fin 257 → R := Fin.snoc (α := fun _ => R) (fun m => ∑ t, x.c t * if t ≤ m then kappa w (m - t) else -kappa w (256 + m - t)) (late w .pad)
/-- A table read at the two indices, as a polynomial of degree 10 in their bits. -/
def read (T : Fin 32 → Fin 32 → ℤ) : R := let is (s : Fin 2) (j : Fin 32) : R := ∏ i : Fin 5, if j.val.testBit i then w (.inl (.index s i)) else 1 - w (.inl (.index s i))
  ∑ j, ∑ j', T j j' * (is 0 j * is 1 j')
def radius : R := read w x.lo + late w .low
def inner : R := ∑ i, key x w i * ∑ t, x.O i t * a w t
def slack : R := ∑ i : Fin 8, (if i = 7 then 847257545 else 19 ^ i.val) * w (.inr (.inr (.slack i)))
/-- The laws: a range for each digit, and ten relations. -/
inductive Law | range (p : Place) | norm | high | rest | room | cut | score | link (j : Fin 4) deriving DecidableEq, Fintype
def law : Law → R
  | .range p => (radix p).elim 0 fun r => ∏ i ∈ range r.2, (w p - (r.1 + i : ℤ))
  | .norm => ∑ t, a w t ^ 2 + late w .norm - 4101 ^ 2
  | .high => read w x.hi - radius x w - late w .high
  | .rest => x.b ^ 2 - ∑ i, key x w i ^ 2 - late w .rest
  | .room => 2 * late w .pad - late w .rest - late w .room
  | .cut => inner x w - 19 ^ 5 * late w .n₁ - late w .n₀
  | .score => x.o - w (.inl .coin) + x.half + x.m₀ * radius x w * late w .n₁ - slack w
  | .link j => w (.inl (.link j)) + x.lam j * w (.inl .coin) - x.ℓ j
end Values
/-- The laws as polynomials. -/
def form (x : Public) (l : Law) : MvPolynomial Place (ZMod P) := law x X l

/-- What the laws say of integers `z` behind the witness. -/
structure Facts (x : Public) (z : Place → ℤ) : Prop where
  ranges : (∀ t, |a z t| ≤ 3429) ∧ (0 ≤ kappa z 0 ∧ kappa z 0 ≤ 13717) ∧ ∀ n ≠ 0, |kappa z n| ≤ 544
  norm : ∑ t, a z t ^ 2 ≤ 4101 ^ 2
  shell : ∃ j j' : Fin 32, (∀ i : Fin 5, z (.inl (.index 0 i)) = (j.val.testBit i).toNat ∧ z (.inl (.index 1 i)) = (j'.val.testBit i).toNat) ∧ x.lo j j' ≤ radius x z ∧ radius x z ≤ x.hi j j'
  length : ∑ i, key x z i ^ 2 ≤ x.b ^ 2 ∧ late z .pad = Int.sqrt (x.b ^ 2 - ∑ m : Fin 256, key x z m.castSucc ^ 2)
  cut : inner x z = 19 ^ 5 * late z .n₁ + late z .n₀ ∧ |x.m₀ * radius x z * late z .n₁| < 0.12 * (P : ℝ)
  score : ∃ n : ℤ, n ≡ x.o - z (.inl .coin) [ZMOD P] ∧ |n * unit + (x.b / scale x) ^ 2 / 2 + radius x z * inner x z / (2 ^ 36 * scale x)| ≤ 0.0036 + 1.3 / 10 ^ 6
  link : ∀ j, z (.inl (.link j)) + x.lam j * z (.inl .coin) ≡ x.ℓ j [ZMOD P]

/-- **Table 1.** The counts, the degrees, the value of `m₀` at `B = 0.16`, a slack with no gap, and a sum under 0.0037 nat of slack, remainder and the `8 · 10⁻⁵` of Glaze's Lemma R. -/
def Table : Prop := (Fintype.card Leaf = 786 ∧ Fintype.card Key = 385 ∧ Fintype.card Late = 40) ∧
  (∀ x l, (form x l).totalDegree ≤ 19) ∧ (∀ x, (form x .score).totalDegree ≤ 11) ∧ ⌈6 * 19 ^ 5 * 0.16 / (56000 * Real.log 2)⌉ = 62 ∧
  (∀ s : ℤ, |s| ≤ 2141450959 ↔ ∃ z : Place → ℤ, (∀ i, law (R := ℤ) ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ z (.range (.inr (.inr (.slack i)))) = 0) ∧ slack z = s) ∧
  2141450959 * unit ≤ 0.0036 ∧ (0.0036 + 1.3 / 10 ^ 6 + 8 / 10 ^ 5 : ℝ) < 0.0037

/-- **Lemma P1.** A witness that meets all laws modulo `P` stands for integers with these facts. -/
def NoWrap : Prop := ∀ (x : Public) (w : Place → ZMod P), x.Ranged → (∀ l, eval w (form x l) = 0) → ∃ z : Place → ℤ, (∀ p, (z p : ZMod P) = w p) ∧ Facts x z

end Glaze.Vole.Relation
