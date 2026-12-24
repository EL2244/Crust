import Ml87.Common.Regularity.Proof.FineSplit
-- A copy of `Common.Regularity.Proof.Windows` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # Sums over frequencies for narrow windows -/
noncomputable section
namespace Common.Regularity.Windows
open Classical Finset
open scoped BigOperators

/-- The modulus of the character sum of W consecutive values, against W. -/
def dir (W : ℕ) (x : Fq) : ℝ := ‖hat (span 0 W) x‖ / W
/-- The nonzero frequencies that live in at least a and at most b slots. -/
def freqs (a b : ℕ) : Finset (Vec 8 Fq) := {v ∈ univ.erase 0 | a ≤ #(slots v) ∧ #(slots v) ≤ b}
/-- The part of the Fourier sum on these frequencies. -/
def part (a b : ℕ) (psiY psiW : Fq → ℝ) (A : Mat) : ℝ :=
  ∑ v ∈ freqs a b, (∏ k, psiW (v k)) * ∏ i, psiY (adj A v i)
/-- The mean modulus at a coefficient that is opened with chance c. -/
def mix (c : ℝ) (f : Fq → ℝ) (x : Fq) : ℝ := (1 - c) * f x + c
/-- A weight of the envelope for windows of 15 bits. -/
def chiZ : ℝ := (8 * 32767 + 3136) / q
/-- The same for windows of 13 bits. -/
def chiR : ℝ := (32 * 8191 + 6416) / q
/-! ## The steps -/

/-- Exponents that sum to 256, one for each place of a run of |J| coefficients. -/
def Runs : Prop := ∀ (psi : Fq → ℝ) (J : Finset (Fin 256)) (e : Fin #J → ℕ), Shape psi → ∑ p, e p = 256 →
  total psi J ≤ ∏ p, power psi (e p)
/-- The mean of a part from bounds for each set of slots. -/
def PartMean : Prop := ∀ (a b : ℕ) (psiY psiW : Fq → ℝ) (B : ℕ → ℝ), Shape psiY → Shape psiW → 0 < a →
  (∀ J : Finset (Fin 256), a ≤ #J → #J ≤ b → (total psiY J / q ^ #J) ^ 7 * (total psiW J ^ 8 - 1) ≤ B #J) →
  𝔼 A, part a b psiY psiW A ≤ ∑ s ∈ Icc a b, Nat.choose 256 s * B s
/-- Parseval's identity for a window, the sum of fourth powers, and the envelopes. -/
def Dirichlet : Prop := ∀ W : ℕ, 0 < W → 2 * W ≤ q → Shape (dir W) ∧ power (dir W) 2 = q / W ∧
  power (dir W) 4 = q * (2 * W ^ 2 + 1) / (3 * W ^ 3) ∧
  ∀ x : Fq, x ≠ 0 → dir W x = |Real.sin (Real.pi * W * x.valMinAbs.natAbs / q)| /
    (W * Real.sin (Real.pi * x.valMinAbs.natAbs / q))

end Common.Regularity.Windows
