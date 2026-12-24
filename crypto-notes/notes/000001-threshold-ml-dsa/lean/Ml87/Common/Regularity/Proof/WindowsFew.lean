import Ml87.Common.Regularity.Proof.WindowsPower
import Ml87.Common.Regularity.Proof.Few
-- A copy of `Common.Regularity.Proof.WindowsFew` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # The frequencies that live in at most 85 slots -/
noncomputable section
set_option exponentiation.threshold 6000
namespace Common.Regularity.Windows
open Classical Finset _root_.Common.Regularity.Num _root_.Common.Regularity.Slots
open scoped BigOperators
attribute [local irreducible] ideal slots total power

theorem few_le {psiY psiW : Fq → ℝ} (hY : Shape psiY) (hW : Shape psiW) {J : Finset (Fin 256)} {s : ℕ} {y T : ℝ}
    (hy : total psiY J ≤ y) (T1 : 1 ≤ T) (hT : total psiW J ≤ T) :
    (total psiY J / q ^ s) ^ 7 * (total psiW J ^ 8 - 1) ≤ (y / q ^ s) ^ 7 * (T ^ 8 - 1) := by
  have y0 := total_nonneg hY J
  have f0 := total_nonneg hW J
  have p : 0 ≤ T ^ 8 - 1 := sub_nonneg.2 (one_le_pow₀ T1)
  generalize total psiY J = a at *
  generalize total psiW J = b at *
  calc (a / q ^ s) ^ 7 * (b ^ 8 - 1) ≤ (a / q ^ s) ^ 7 * (T ^ 8 - 1) := by gcongr
    _ ≤ _ := by gcongr

theorem both_le {psiY psiW : Fq → ℝ} (hY : Shape psiY) (hW : Shape psiW) {J : Finset (Fin 256)} {s : ℕ} {y w : ℝ}
    (hy : total psiY J ≤ y) (hw : total psiW J ≤ w) :
    (total psiY J / q ^ s) ^ 7 * (total psiW J ^ 8 - 1) ≤ (y / q ^ s) ^ 7 * w ^ 8 := by
  have y0 := total_nonneg hY J
  have f0 := total_nonneg hW J
  generalize total psiY J = a at *
  generalize total psiW J = b at *
  have := y0.trans hy
  calc (a / q ^ s) ^ 7 * (b ^ 8 - 1) ≤ (a / q ^ s) ^ 7 * b ^ 8 := by gcongr; linarith
    _ ≤ _ := by gcongr

theorem total_le {psi : Fq → ℝ} (hs : Shape psi) {J : Finset (Fin 256)} {s m : ℕ} (hJ : #J = s) (hm : 0 < m)
    (hms : m * s ≤ 256) {y : ℝ} (hy : power psi m ≤ y) : total psi J ≤ y ^ s :=
  (blocks psi J m hs hm (hJ ▸ hms)).trans (hJ ▸ pow_le_pow_left₀ (power_nonneg hs m) hy _)

theorem many_le {psiY psiW : Fq → ℝ} (hY : Shape psiY) (hW : Shape psiW) {J : Finset (Fin 256)} {m : ℕ} (hm : 0 < m)
    (hms : m * #J ≤ 256) {y w : ℝ} (hy : power psiY m ≤ y) (hw : power psiW m ≤ w) :
    (total psiY J / q ^ #J) ^ 7 * (total psiW J ^ 8 - 1) ≤ (y ^ 7 * w ^ 8 / q ^ 7) ^ #J := by
  refine (both_le hY hW (total_le hY rfl hm hms hy) (total_le hW rfl hm hms hw)).trans_eq ?_
  generalize (q : ℝ) = Q
  simp only [div_pow, mul_pow, ← pow_mul, mul_comm #J]
  ring

end Common.Regularity.Windows
