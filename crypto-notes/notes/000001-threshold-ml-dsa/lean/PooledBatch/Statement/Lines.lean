import Mathlib
/-! # The batch proof of the pooled pick: the field and the codes

The argument of `specs/glaze-pooled-proof.md` commits to words of Reed–Solomon codes under Merkle roots. A word gives a
value for each column at each point. This file defines the prime and four codes at the sizes of that specification, each with an agreement and a number `B`, and the half of a word.

`TheField` says that the field and the points of the specification exist.

**Limits.** No claim here bounds the number of polynomials near a word, the number of bad values on a line of two words or the chance that a false proof is accepted. -/
noncomputable section
namespace PooledBatch
open Classical Finset Polynomial

/-- The prime `P`. Challenges lie in a field of `q = P⁴` elements. -/
def P : ℕ := 524243 * 2 ^ 53 + 1

/-- The agreement `A = ⌈τ N⌉` of a tree with `N` points and the rate `ρ = d/N`, where `τ = (1 + 1/64) √ρ`. -/
def agreement (N d : ℕ) : ℕ := ⌈(1 + 1 / 64 : ℝ) * √((d : ℝ) / N) * N⌉₊

/-- A code: the polynomials of degree under `d` on `N` points, read at the agreement `A`. The number `μ` enters only `Code.bound`. -/
structure Code where
  (N d A μ : ℕ)

/-- Trees 1 and 2: short columns of `2^15` entries on `2^19` points. -/
def trees : Code := ⟨2 ^ 19, 2 ^ 15, agreement (2 ^ 19) (2 ^ 15), 32⟩
/-- The first level: columns of `2^12` entries on `2^17` points. -/
def level1 : Code := ⟨2 ^ 17, 2 ^ 12, agreement (2 ^ 17) (2 ^ 12), 32⟩
/-- The second level: columns of `2^9` entries on `2^15` points. -/
def level2 : Code := ⟨2 ^ 15, 2 ^ 9, agreement (2 ^ 15) (2 ^ 9), 32⟩
/-- The count `c` of long columns, when a long column has `2^m` rows. -/
def columns (m : ℕ) : ℕ := 12 + 2 ^ (18 - m)
/-- The length of the vector `π` of pads: one pad for each message of steps 2 to 5, four for each of 57 products, one more,
and 87 free values. -/
def padCount (m : ℕ) : ℕ := (19 * 18 + 19 * 4) + (1 + 8 * 3 + 5) + 10 * m + (columns m + 1) + 4 * 57 + 1 + 87
/-- The columns `π` and `M'` of tree 2, on its points and at its agreement. -/
def pads (m : ℕ) : Code := ⟨2 ^ 19, padCount m, trees.A, 3⟩
/-- The four codes, the last at its length in each of the three shapes. -/
def codes : List Code := [trees, level1, level2, pads 16, pads 17, pads 18]
/-- `B = N²(2μ + 1)³/3(d - 1)`. -/
def Code.bound (c : Code) : ℝ := (c.N : ℝ) ^ 2 * (2 * c.μ + 1) ^ 3 / (3 * (c.d - 1))

section
variable {E W : Type} [Field E] (c : Code) (x : Fin c.N → E)

/-- The half of a word whose columns have the top bit `b` in the number of their part. -/
def half {k : ℕ} (u : Fin c.N → W × (Fin (k + 1) → Bool) → E) (b : Bool) : Fin c.N → W × (Fin k → Bool) → E :=
  fun i w => u i (w.1, Fin.cons b w.2)

end

/-! ## The claim -/

/-- **The field and the points.** `P` is prime and `X⁴ - 3` is irreducible, so `F_P[X]/(X⁴ - 3)` is a field of `P⁴` elements. The
generator of the points of each code has the order `N`, so its powers are `N` distinct points. -/
def TheField : Prop := P.Prime ∧ Irreducible (X ^ 4 - C 3 : (ZMod P)[X]) ∧
  ∀ c ∈ codes, orderOf ((3 : ZMod P) ^ ((P - 1) / c.N)) = c.N

end PooledBatch
