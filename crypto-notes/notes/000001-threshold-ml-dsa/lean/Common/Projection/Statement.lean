import Common.Dist
/-! # The projection lemma

This is a modular Johnson-Lindenstrauss lemma, of the kind that lattice proof systems use to test lengths (Gentry, Halevi
and Lyubashevsky, ePrint 2021/1397, Corollary 3.3; Lyubashevsky, Nguyen and Plançon, ePrint 2022/284, Lemma 2.9). Fix a
modulus M ≥ 4 b, a vector v whose centred norm modulo M is at least b, and an offset o. Then draw a ternary matrix Π of
k rows, with entries 0 (chance 1/2) and 1 or -1 (chance 1/4 each), each read from two uniform bits. The centred norm of
Π v + o modulo M is at most √c b with chance at most exp(2.5 c) 0.54109^k. For fixed c this falls exponentially in k,
and it says nothing from c near k/4 on. Both v and o are fixed before the matrix. The matrix is one uniform draw: a
protocol that expands it from a coin by a hash, retries, or makes several tests pays for that apart. Graupel's key
generation takes 512 rows at c = 88, and unaided Moulin's engine 256 rows at c = 25. -/
noncomputable section
namespace Common.Projection
open Classical
open scoped ENNReal

/-- A ternary entry from two uniform bits: 0, 0, 1 or -1. -/
def ternary : Fin 4 → ℤ := ![0, 0, 1, -1]
/-- The squared norm of a vector of centred representatives modulo M. -/
def normSq {ι : Type} [Fintype ι] (M : ℕ) (v : ι → ℤ) : ℤ := ∑ i, ((v i : ZMod M).valMinAbs) ^ 2
/-- The image of v under the ternary matrix that the bits u give, plus an offset o. -/
def image {ι κ : Type} [Fintype ι] (u : κ → ι → Fin 4) (v : ι → ℤ) (o : κ → ℤ) : κ → ℤ :=
  fun r => (∑ i, ternary (u r i) * v i) + o r
/-- The chance, over a uniform ternary matrix of k rows, that the image of v plus o has squared norm at most c b^2
modulo M. -/
def shrinks (k : ℕ) {ι : Type} [Fintype ι] (M : ℕ) (c b : ℝ) (v : ι → ℤ) (o : Fin k → ℤ) : ℝ≥0∞ :=
  mean (PMF.uniformOfFintype (Fin k → ι → Fin 4)) fun u =>
    if ((normSq M (image u v o) : ℤ) : ℝ) ≤ c * b ^ 2 then 1 else 0
/-- The bound for k rows, with the constant r for each row. -/
def ClaimAt (r : ℝ) : Prop := ∀ (k : ℕ) (c b : ℝ) (ι : Type) [Fintype ι] (M : ℕ) (v : ι → ℤ) (o : Fin k → ℤ),
  0 < b → 0 ≤ c → 4 * b ≤ M → b ^ 2 ≤ ((normSq M v : ℤ) : ℝ) →
  shrinks k M c b v o ≤ ENNReal.ofReal (Real.exp (5 / 2 * c) * r ^ k)
/-- The projection lemma: if M is at least 4 b and v has centred norm at least b, then for any offset, fixed with v
before the matrix, the image under a uniform ternary matrix of k rows has centred squared norm at most c b^2 with chance
at most exp(2.5 c) 0.54109^k. -/
def Claim : Prop := ClaimAt (54109 / 100000)
/-- The two uses: 256 rows at c = 25 give 2^-136.66, and 512 rows at c = 88 give 2^-136.26. -/
def Figures : Prop :=
  Real.exp (5 / 2 * 25) * (54109 / 100000 : ℝ) ^ 256 ≤ (2 : ℝ) ^ (-136.66 : ℝ) ∧
  Real.exp (5 / 2 * 88) * (54109 / 100000 : ℝ) ^ 512 ≤ (2 : ℝ) ^ (-136.26 : ℝ)
/-- The lemma at k rows and c, with the bound ε. -/
def Use (k : ℕ) (c : ℝ) (ε : ℝ≥0∞) : Prop := ∀ (b : ℝ) (ι : Type) [Fintype ι] (M : ℕ) (v : ι → ℤ) (o : Fin k → ℤ),
  0 < b → 4 * b ≤ M → b ^ 2 ≤ ((normSq M v : ℤ) : ℝ) → shrinks k M c b v o ≤ ε
/-- The two uses, as bounds on the chance itself. -/
def Uses : Prop := Use 256 25 (2 ^ (-136.66 : ℝ)) ∧ Use 512 88 (2 ^ (-136.26 : ℝ))
end Common.Projection
