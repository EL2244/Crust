import Graupel.Statement.Resharing.FromCca
/-! # Graupel across resharing: the size of the terms on ML-KEM

The statements show how the sum over single capsules grows with the line of committees and with the spread of capsules,
and that the three rates can be met together. -/
noncomputable section
namespace Graupel.Reshare.Rates
open Classical Finset Common Common.Threshold

/-- A line of k + 1 committees of 128 parties with threshold 64. -/
def full (k : ℕ) : Line := ⟨k, fun _ => 64, fun _ => 128⟩
/-- With no corrupt party, such a line fits, and the cap that holds for each adversary sums to (k + 1) 2 ^ 39 capsules. If
the worst key has no better rate than 1, the terms on ML-KEM are at least this count times the mean rate δ, up to 2 ^ 40. -/
def Grows : Prop := ∀ k, Fits (L := full k) ∅ ∧ ∑ s, most (L := full k) ∅ s = (k + 1) * 2 ^ 39 ∧
  ∀ (E : Evaluator) (kem : Kem) (F : Prims E (full k) kem.CT) moment (A : Adversary F) (ρ : Rates kem), ρ.δ' = 1 →
    min ((k + 1) * 2 ^ 39 * ρ.δ) (2 ^ 40) ≤ outerCca F ∅ moment A ρ (most ∅)
/-- At δ = 2 ^ (-174.8), this floor is 2 ^ (-134.8) for two committees, passes the evaluator's error 2 ^ (-130.9) at 32
committees, and is 2 ^ (-111.8) at 2 ^ 24 committees. -/
def Figures : Prop := 2 * 2 ^ 39 * 2 ^ (-174.8 : ℝ) = (2 : ℝ) ^ (-134.8 : ℝ) ∧
  (2 : ℝ) ^ (-130.9 : ℝ) < 32 * 2 ^ 39 * 2 ^ (-174.8 : ℝ) ∧ 2 ^ 24 * 2 ^ 39 * 2 ^ (-174.8 : ℝ) = (2 : ℝ) ^ (-111.8 : ℝ)
/-- At a spread of 2 ^ (-80) or more, the terms are 1 or more, for each cap. -/
def Void : Prop := ∀ (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT) C moment (A : Adversary F) (ρ : Rates kem)
  cap, 1 / 2 ^ 80 ≤ ρ.γ → 1 ≤ outerCca F C moment A ρ cap
/-- A scheme that hides nothing has the rates 0, 0 and 2 ^ (-256), so the three premises can be met together. -/
def Met : Prop := ∃ (kem : Kem) (ρ : Rates kem), ρ.δ = 0 ∧ ρ.δ' = 0 ∧ ρ.γ = 1 / 2 ^ 256
/-- The four statements. -/
def Claims : Prop := Grows ∧ Figures ∧ Void ∧ Met
end Graupel.Reshare.Rates
