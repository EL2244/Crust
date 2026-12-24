import EarnedNearer.Statement
/-! # Controls for the masked sum: the claims

Each control drops one condition of MaskedSum, keeps all others and shows a case in which the bound fails. All lie on the lattice ℤ,
which is the one coset of a matrix with no rows. -/
noncomputable section
namespace EarnedNearer.Witness
open Classical Finset Real Common RimeCapped
open scoped ENNReal Matrix

/-- The bound of MaskedSum fails. -/
def Fails {t : ℕ} (A : Matrix Empty Unit Fq) (V : Unit → ℝ) (κ : Choice) (h0 M : ℝ) (g : ℕ) (w : Fin t → Empty → Fq) (v : Fin t → Unit → ℝ)
    (p : Fin t → (Unit → ℤ) → ℝ) : Prop :=
  .ofReal (exp (∑ i, gamma κ h0 M g t (len V (v i)))) <
    renyi κ.a (sumOf A w fun i y => phi V (fun j => y j) * p i y) (sumOf A w fun i y => phi V fun j => y j + v i j)
/-- **Control.** On a lattice that the Gaussian does not smooth, the bound fails under all other premises. -/
def NeedsGood : Prop := ∃ (A : Matrix Empty Unit Fq) (V : Unit → ℝ) (κ : Choice) (h0 M : ℝ) (g t : ℕ),
  Fit κ h0 M g t ∧ (∀ j, 0 < V j) ∧ ∃ (w : Fin t → Empty → Fq) (v : Fin t → Unit → ℝ) (p : Fin t → (Unit → ℤ) → ℝ),
    (∀ i, κ.clip M (len V (v i)) ≤ 1 / 2) ∧ (∀ i y, InBand κ.d0 (theta V M (v i) y) (p i y)) ∧ Fails A V κ h0 M g w v p
/-- **Control.** For tests that may accept far under min(1, e^θ), but do accept at some point, the bound fails under all other premises. -/
def NeedsBand : Prop := ∃ (A : Matrix Empty Unit Fq) (V : Unit → ℝ) (κ : Choice) (h0 M : ℝ) (g t : ℕ),
  Fit κ h0 M g t ∧ (∀ j, 0 < V j) ∧ Good κ A V ∧ ∃ (w : Fin t → Empty → Fq) (v : Fin t → Unit → ℝ) (p : Fin t → (Unit → ℤ) → ℝ),
    (∀ i, κ.clip M (len V (v i)) ≤ 1 / 2) ∧ (∀ i y, 0 ≤ p i y ∧ p i y ≤ min 1 (exp (theta V M (v i) y))) ∧ (∀ i, ∃ y, 0 < p i y) ∧
    Fails A V κ h0 M g w v p
/-- **Control.** If each nonce shows, and not only the sum, the bound fails under all premises. -/
def NeedsSum : Prop := ∃ (A : Matrix Empty Unit Fq) (V : Unit → ℝ) (κ : Choice) (h0 M : ℝ) (g t : ℕ),
  Fit κ h0 M g t ∧ (∀ j, 0 < V j) ∧ Good κ A V ∧ ∃ (w : Fin t → Empty → Fq) (v : Fin t → Unit → ℝ) (p : Fin t → (Unit → ℤ) → ℝ),
    (∀ i, κ.clip M (len V (v i)) ≤ 1 / 2) ∧ (∀ i y, InBand κ.d0 (theta V M (v i) y) (p i y)) ∧
    .ofReal (exp (∑ i, gamma κ h0 M g t (len V (v i)))) <
      renyi κ.a (each t fun i => weighted fun y => if A *ᵥ Smoothing.red y = w i then phi V (fun j => y j) * p i y else 0)
        (each t fun i => weighted fun y => if A *ᵥ Smoothing.red y = w i then phi V fun j => y j + v i j else 0)
end EarnedNearer.Witness
