import Rime.Proof.Lemmas.Hybrids.GPBase

open scoped ENNReal BigOperators Classical
open MeasureTheory

namespace Rime.Lemmas.Hybrids.GP

set_option linter.unusedSectionVars false

variable {κ G ι : Type} [Fintype κ] [AddCommGroup G] [Fintype G]
  {σ : κ → ℝ}

noncomputable def wd (σ : κ → ℝ) (k : ℕ) : κ → ℝ := fun i => √(k : ℝ) * σ i

theorem wd_one (σ : κ → ℝ) : wd σ 1 = σ := by funext i; simp [wd]

theorem wd_pos (hσ : ∀ i, 0 < σ i) {k : ℕ} (hk : 0 < k) (i : κ) : 0 < wd σ k i :=
  mul_pos (Real.sqrt_pos.2 (by exact_mod_cast hk)) (hσ i)

theorem le_sqrt2_cond (hσ : ∀ i, 0 < σ i) {k : ℝ} (hk : 1 ≤ k) (j : κ) :
    σ j ≤ √2 * (σ j * √(k / (k + 1))) := by
  have h1 : (1 : ℝ) ≤ √2 * √(k / (k + 1)) := by
    rw [← Real.sqrt_mul (by norm_num)]
    exact Real.one_le_sqrt.2 (by rw [mul_div_assoc', le_div_iff₀ (by linarith)]; linarith)
  nlinarith [hσ j]

theorem step_term (hσ : ∀ i, 0 < σ i) {k : ℕ} (hk : 0 < k) (v V : κ → ℝ) (z r : κ → ℤ) :
    Nw σ (-v) r * Nw (wd σ k) (-V) (z - r) =
      Nw (wd σ (k + 1)) (-(v + V)) z *
        Nw (fun i => σ i * √((k : ℝ) / (k + 1))) (fun i => ((z i : ℝ) + (v + V) i) / (k + 1) - v i) r := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  unfold Nw
  rw [← ENNReal.ofReal_mul (Nd_nonneg hσ _), ← ENNReal.ofReal_mul (Nd_nonneg (wd_pos hσ (Nat.succ_pos k)) _)]
  congr 1
  have := Nd_mul hσ hk' (fun j => (r j : ℝ) - (-v) j) (fun j => ((z - r) j : ℝ) - (-V) j)
  rw [show wd σ k = fun i => √(k : ℝ) * σ i from rfl, this,
    show wd σ (k + 1) = fun i => √((k : ℝ) + 1) * σ i from by funext i; simp [wd]]
  push_cast
  congr 1
  · congr 1; funext i; simp [Pi.add_apply]; ring
  · congr 1; funext i; simp [Pi.add_apply]; ring

end Rime.Lemmas.Hybrids.GP
