import Common.Regularity.Proof.FineSplit
/-! # Sums over frequencies for narrow windows

When each coefficient of y and of A y is known up to a window, the gap to a uniform vector is split by the number of
slots in which a frequency lives. Few slots take sums of moduli, and many slots take sums of squares. -/
noncomputable section
namespace Common.Regularity.Windows
open Classical Finset
open scoped BigOperators

/-- The modulus of the character sum of W consecutive values, against W. -/
def dir (W : ℕ) (x : Fq) : ℝ := ‖hat (span 0 W) x‖ / W
/-- The nonzero frequencies that live in at least a and at most b slots. -/
def freqs (a b : ℕ) : Finset (Vec 6 Fq) := {v ∈ univ.erase 0 | a ≤ #(slots v) ∧ #(slots v) ≤ b}
/-- The part of the Fourier sum on these frequencies. -/
def part (a b : ℕ) (psiY psiW : Fq → ℝ) (A : Mat) : ℝ :=
  ∑ v ∈ freqs a b, (∏ k, psiW (v k)) * ∏ i, psiY (adj A v i)
/-- The mean modulus at a coefficient that is opened with chance c. -/
def mix (c : ℝ) (f : Fq → ℝ) (x : Fq) : ℝ := (1 - c) * f x + c
/-- The square of a modulus, raised by t and scaled to 1 at the frequency 0. The sum over all sets P of
t^|P| times the product of the squares outside P is the product of the factors f^2 + t. -/
def lift (t : ℝ) (f : Fq → ℝ) (x : Fq) : ℝ := (f x ^ 2 + t) / (1 + t)
/-- The mean squared modulus of sets of W values that are intervals except with chance c. -/
def Spread (W : ℕ) (c : ℝ) (G : Fq → ℝ) : Prop :=
  Shape G ∧ power G 1 ≤ q / W ∧ ∀ x, G x ≤ mix c (fun z => dir W z ^ 2) x

/-- The chance that a coefficient of the response lies in the band, for masks of 15 bits. -/
def chiZ : ℝ := (8 * 32767 + 3136) / q
/-- The largest chance that a coefficient of the low part lies in the band, for masks of 13 bits. -/
def chiR : ℝ := (32 * 8191 + 6416) / q
/-- The bound on the distance of one attempt with masks of 15 and 13 bits, a band of at most 120 coefficients, and at
most 145 windows of the low part opened in the analysis of a stopped attempt. -/
def eta (G : Fq → ℝ) (A : Mat) : ℝ :=
  3 / 2 * part 1 85 (mix chiZ (dir 32768)) (mix chiR (dir 8192)) A +
  1 / 2 * (√(2 ^ 976 * part 86 128 (lift (1 / 2 ^ 8) (dir 32768)) (lift (1 / 2 ^ 8) (dir 8192)) A) +
    √(2 ^ 1921 * part 129 256 (lift (1 / 2 ^ 16) (dir 32768)) (lift (1 / 2 ^ 16) (dir 8192)) A)) +
  (√(2 ^ 1033 * part 86 128 G (lift (1 / 2 ^ 7) (dir 8192)) A) +
    √(2 ^ 1886 * part 129 160 G (lift (1 / 2 ^ 13) (dir 8192)) A) +
    √(2 ^ 2031 * part 161 256 G (lift (1 / 2 ^ 14) (dir 8192)) A)) + 1 / 2 ^ 208
/-- The mean of the bound over a uniform matrix. -/
def MeanEta : Prop := ∀ G, Spread 32768 (8 * 32767 / q) G → (∀ A, 0 ≤ eta G A) ∧ 𝔼 A, eta G A ≤ 1 / 2 ^ 200

/-! ## The steps -/

/-- Exponents that sum to 256, one for each place of a run of |J| coefficients. -/
def Runs : Prop := ∀ (psi : Fq → ℝ) (J : Finset (Fin 256)) (e : Fin #J → ℕ), Shape psi → ∑ p, e p = 256 →
  total psi J ≤ ∏ p, power psi (e p)
/-- The mean of a part from bounds for each set of slots. -/
def PartMean : Prop := ∀ (a b : ℕ) (psiY psiW : Fq → ℝ) (B : ℕ → ℝ), Shape psiY → Shape psiW → 0 < a →
  (∀ J : Finset (Fin 256), a ≤ #J → #J ≤ b → (total psiY J / q ^ #J) ^ 5 * (total psiW J ^ 6 - 1) ≤ B #J) →
  𝔼 A, part a b psiY psiW A ≤ ∑ s ∈ Icc a b, Nat.choose 256 s * B s
/-- Parseval's identity for a window, the sum of fourth powers, and the envelopes. -/
def Dirichlet : Prop := ∀ W : ℕ, 0 < W → 2 * W ≤ q → Shape (dir W) ∧ power (dir W) 2 = q / W ∧
  power (dir W) 4 = q * (2 * W ^ 2 + 1) / (3 * W ^ 3) ∧
  ∀ x : Fq, x ≠ 0 → dir W x = |Real.sin (Real.pi * W * x.valMinAbs.natAbs / q)| /
    (W * Real.sin (Real.pi * x.valMinAbs.natAbs / q))

end Common.Regularity.Windows
