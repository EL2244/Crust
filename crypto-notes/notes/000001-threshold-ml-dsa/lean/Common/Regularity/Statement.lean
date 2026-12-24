import Common.MLDSA
/-! # How far A y is from uniform on products of sets

The nonce `y` has 25,600 bits and `A y` has 35,328, so `A y` is far from uniform. It still looks uniform to
every test that reads little of each coefficient. A Fourier sum bounds the gap for each matrix `A`. The function
`fine` is this sum for the sets that one attempt of ML-DSA-65's signer tells apart, and its mean over a uniform matrix is
at most `2^-395`. Bienstock, de Castro, Polychroniadou, Shah and Takahashi (ePrint 2026/3044) state
that rejected ML-DSA transcripts can be simulated statistically. Devevey,
Fallahpour, Passelègue and Stehlé (ePrint 2023/245, Theorem 1) prove such a simulation where the nonce has more entropy
than the whole commitment, which ML-DSA's has not. -/
noncomputable section
namespace Common.Regularity
open Classical Finset
open scoped BigOperators

/-- The character sum of the set `S` at the frequency `x`: the sum of `exp(2 π i x s / q)` over `s` in `S`. -/
def hat (S : Finset Fq) (x : Fq) : ℂ := ∑ s ∈ S, ZMod.stdAddChar (x * s)
/-- The adjoint of `A` for the dot product of coefficients. -/
def adj (A : Mat) (v : Vec 6 Fq) : Vec 5 Fq := fun i => ∑ k, v k * A.app (Pi.single i (1 : Fq)) k

/-! ## One matrix -/
/-- For `y` uniform on the product of the sets `Y i`, the chance that `A y` lies in the product of the sets `W k` is near
that product's share of all vectors. -/
def OneMatrix : Prop := ∀ (A : Mat) (Y : Vec 5 (Finset Fq)) (W : Vec 6 (Finset Fq)), (∀ i, (Y i).Nonempty) →
  |(#{y ∈ Fintype.piFinset Y | ∀ k, A.app y k ∈ W k} : ℝ) / (∏ i, (#(Y i) : ℝ)) - ∏ k, (#(W k) / q : ℝ)| ≤
    ∑ v ∈ univ.erase 0, (∏ k, ‖hat (W k) (v k)‖ / q) * ∏ i, ‖hat (Y i) (adj A v i)‖ / #(Y i)
/-- The marks cut `S` into pieces, and `psi` bounds the sum of the pieces' character sums against the size of `S`. -/
def Envelope {β : Type} [Fintype β] (psi : Fq → ℝ) (S : Finset Fq) (mark : Fq → β) : Prop :=
  ∀ x, ∑ b, ‖hat {s ∈ S | mark s = b} x‖ ≤ #S * psi x
def bound (psiY psiW : Fq → ℝ) (A : Mat) : ℝ := ∑ v ∈ univ.erase 0, (∏ k, psiW (v k)) * ∏ i, psiY (adj A v i)
/-- The view of `y` and `w`: the cell of each coefficient of `w`, and a mark on each coefficient of `y` and of `w`. The
marks may depend on all the cells. -/
def view {κ β γ : Type} (cell : Fq → κ) (f : Vec 6 κ → Vec 5 (Fq → β)) (g : Vec 6 κ → Vec 6 (Fq → γ))
    (y : Vec 5 Fq) (w : Vec 6 Fq) : Vec 6 κ × Vec 5 β × Vec 6 γ :=
  let a : Vec 6 κ := fun k => cell (w k)
  (a, fun i => f a i (y i), fun k => g a k (w k))
/-- For `y` uniform on a power of `Y`, no test `D` tells the view of `y` and `A y` from the view of `y` and a uniform
`w` with an advantage above half the bound. -/
def Pieces : Prop := ∀ (κ β γ : Type) [Fintype κ] [Fintype β] [Fintype γ] (A : Mat) (Y : Finset Fq) (cell : Fq → κ)
    (f : Vec 6 κ → Vec 5 (Fq → β)) (g : Vec 6 κ → Vec 6 (Fq → γ)) (psiY psiW : Fq → ℝ)
    (D : Vec 6 κ × Vec 5 β × Vec 6 γ → ℝ), Y.Nonempty → (∀ a i, Envelope psiY Y (f a i)) →
  (∀ a k, Envelope psiW {w | cell w = a k} (g a k)) → (∀ x, 0 ≤ D x ∧ D x ≤ 1) →
  |(𝔼 y ∈ Fintype.piFinset fun _ => Y, D (view cell f g y (A.app y))) -
    𝔼 y ∈ Fintype.piFinset fun _ => Y, 𝔼 w, D (view cell f g y w)| ≤ bound psiY psiW A / 2

/-! ## The sets of one attempt -/
/-- The envelope for a coefficient of `y`, at a frequency of size `n`. -/
def phiY (n : ℕ) : ℝ := if n ≤ 2 then 1 - n ^ 2 / 42 else if n ≤ 14 then 17 / 20 else 12 / n
/-- The envelope for a coefficient of `A y`, at a frequency of size `n`. -/
def phiF (n : ℕ) : ℝ := if n ≤ 10 then 1 - 3 * n ^ 2 / 2000 else if n ≤ 16384 then 10.19 / n + 0.00076 else 33 / n
def psiY (x : Fq) : ℝ := phiY x.valMinAbs.natAbs
def psiF (x : Fq) : ℝ := phiF x.valMinAbs.natAbs
/-- The irregularity of the matrix `A`. -/
def fine (A : Mat) : ℝ := bound psiY psiF A
/-- The `n` consecutive values from `a`. -/
def span (a : ℤ) (n : ℕ) : Finset Fq := (range n).image fun j : ℕ => ((a + j : ℤ) : Fq)
/-- The range of a coefficient of `y`, cut into the values that pass the test on `z` and the rest. -/
def EnvY : Prop := ∀ a b : ℤ, span b 1048183 ⊆ span a 1048576 → ∀ x,
  ‖hat (span b 1048183) x‖ + ‖hat (span a 1048576 \ span b 1048183) x‖ ≤ 1048576 * psiY x
/-- The values with one high part, cut into those that fail the test on low bits and two intervals of values that pass. -/
def EnvF : Prop := ∀ (a b : ℤ) (C n₁ n₂ : ℕ), C = 523776 ∨ C = 523777 → n₁ + n₂ = 523383 → span b 523383 ⊆ span a C →
  ∀ x, ‖hat (span a C \ span b 523383) x‖ + ‖hat (span b n₁) x‖ + ‖hat (span (b + n₁) n₂) x‖ ≤ C * psiF x
/-- The mean irregularity of a uniform matrix. -/
def MeanFine : Prop := (∀ A, 0 ≤ fine A) ∧ 𝔼 A, fine A ≤ 1 / 2 ^ 395
end Common.Regularity
