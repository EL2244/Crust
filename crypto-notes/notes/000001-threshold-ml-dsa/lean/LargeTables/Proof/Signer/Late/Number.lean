import LargeTables.Proof.Signer.Large

/-! # The number of a new kit is uniform -/
noncomputable section
namespace LargeTables.Signer
open Common Finset Function Classical MoulinTables
open MoulinCores (Chal)
open scoped ENNReal

/-- The dither and the coin. -/
def inner : PMF (Fin (2 ^ 20) × ℕ × ℕ) := do pure (← unif (Fin (2 ^ 20)), ← Row.three.coin)
theorem mean_inner (φ : Fin (2 ^ 20) × ℕ × ℕ → ℝ≥0∞) :
    mean inner φ = mean (unif (Fin (2 ^ 20))) fun U => mean Row.three.coin fun E => φ (U, E) := by
  simp only [inner, mean_bind', mean_pure']
theorem mean_kit (φ : Kit → ℝ≥0∞) : mean Kit.law φ = mean (unif Long) fun o => mean inner fun y => φ ⟨o, y.1, y.2⟩ := by
  simp only [Kit.law, mean_inner, mean_bind', mean_pure']
theorem kitAt_number (s x : Pair) (c : Chal) (D : Long) (U E) : statistic s x c + (kitAt s x c D U E).mask = D := by
  simp only [kitAt, Kit.mask]; ring
/-- A mean over a new kit, with its number first. -/
theorem mean_number (s x : Pair) (c : Chal) (φ : Kit → ℝ≥0∞) :
    mean Kit.law φ = mean (unif Long) fun D => mean inner fun y => φ (kitAt s x c D y.1 y.2) := by
  rw [mean_kit, mean_comm (unif Long), mean_comm (unif Long)]
  refine mean_congr _ fun y _ => ?_
  rw [← mean_unif_equiv (Equiv.addRight (-statistic s x c + 2 ^ 22 * (y.1.val : Long) + 2 ^ 42 * (y.2.1 : Long)))]
  refine mean_congr _ fun D _ => ?_
  simp only [Equiv.coe_addRight, kitAt]
  congr 2; ring
/-- The first part of Lemma 3. -/
theorem numberLaw (s x : Pair) (c : Chal) : (Kit.law.map fun κ => (statistic s x c + κ.mask, κ)) =
    (do let D ← unif Long; pure (D, kitAt s x c D (← unif (Fin (2 ^ 20))) (← Row.three.coin))) := by
  refine ext_mean fun φ => ?_
  rw [mean_map, mean_number s x c]
  simp only [kitAt_number, mean_inner, mean_bind', mean_pure']

end LargeTables.Signer
