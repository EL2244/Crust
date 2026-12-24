import MoulinHelped.Witness.Controls.GameFits
import MoulinHelped.Witness.Controls.RunFitDefs
import MoulinHelped.Witness.Controls.RunPlan
noncomputable section
namespace MoulinHelped.Ablation.Game.Fit
open Classical Finset Function Shared.Games Moulin.Proof Common
open scoped ENNReal

theorem mem_G3_on {ρ : ℕ} {j : Party G3} : j ∈ G3.members ρ ↔ ρ = 0 := by
  exact ⟨fun h => (mem_filter.1 h).2.symm, fun h => mem_filter.2 ⟨mem_univ _, h.symm⟩⟩
theorem G3_on_zero : G3.members 0 = univ := by ext j; simp [mem_G3_on]
theorem G3_on_ne {ρ : ℕ} (h : ρ ≠ 0) : G3.members ρ = ∅ := by ext j; simp [mem_G3_on, h]

theorem ok3 : G3.Ok := by
  refine ⟨fun j => ⟨by simp [G3], by have := j.2; simp only [G3] at this ⊢; omega⟩, fun ρ => ⟨?_, ?_, ?_⟩⟩
  · intro a _ b _ hab; simp only [G3]; exact Nat.succ_lt_succ hab
  · show #(G3.members ρ ∩ ∅) ≤ _; rw [inter_empty, card_empty]; exact Nat.zero_le _
  · by_cases hρ : ρ = 0
    · subst hρ; right
      refine ⟨by simp [G3], by rw [G3_on_zero, Finset.card_univ, Fintype.card_fin]; simp [G3, Setup.minBatch], rfl⟩
    · left; exact G3_on_ne hρ

theorem above3 (G : Setup) : (U3 G).Ok (pay3 G) := by
  refine ⟨fun a s => ?_, ⟨fun s => rfl, fun a s h => ?_, fun e s h r hr => ?_, fun x s h r hr => ?_⟩, fun e o s h => rfl⟩
  · simp only [pay3]; split_ifs <;> simp
  · simp only [U3] at h; simp [pay3, h]
  · simp only [U3, PMF.support_pure] at hr ⊢; rw [hr]; exact h
  · cases x with
    | ora z => simp only [U3, PMF.support_map] at hr ⊢; obtain ⟨y, -, rfl⟩ := hr; exact h
    | look => simp only [U3, PMF.support_pure] at hr ⊢; rw [hr]; exact h
    | next _ _ _ => simp only [U3, PMF.support_pure] at hr ⊢; rw [hr]; exact h
    | sign _ _ _ => simp only [U3, PMF.support_pure] at hr ⊢; rw [hr]; exact h
    | fastSign _ _ _ _ => simp only [U3, PMF.support_pure] at hr ⊢; rw [hr]; exact h
    | fastNext _ _ _ => simp only [U3, PMF.support_pure] at hr ⊢; rw [hr]; exact h
    | peek _ _ => simp only [U3, PMF.support_pure] at hr ⊢; rw [hr]; exact h

theorem small3 : (2⁻¹ : ℝ≥0∞) + (G3.maxRuns : ℝ≥0∞) * ENNReal.ofReal (2 ^ (-329.2 : ℝ)) < 1 := by
  have hx : (2 : ℝ) ^ (-329.2 : ℝ) ≤ 16⁻¹ := by
    calc (2 : ℝ) ^ (-329.2 : ℝ) ≤ (2 : ℝ) ^ (-4 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 16⁻¹ := by rw [Real.rpow_neg (by norm_num)]; norm_num
  have hp : (0 : ℝ) ≤ (2 : ℝ) ^ (-329.2 : ℝ) := by positivity
  have hn : (G3.maxRuns : ℝ≥0∞) = ENNReal.ofReal 4 := by simp [G3]
  have h2 : (2⁻¹ : ℝ≥0∞) = ENNReal.ofReal 2⁻¹ := by rw [ENNReal.ofReal_inv_of_pos (by norm_num)]; simp
  rw [hn, ← ENNReal.ofReal_mul (by norm_num), h2, ← ENNReal.ofReal_add (by norm_num) (by positivity), ← ENNReal.ofReal_one]
  exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by linarith)

theorem fitBeats_of (keeps : Keeps) (loses : Loses) : FitBeats := by
  obtain ⟨A, hA⟩ := loses
  refine ⟨G3, Unit, ρ0, U3 G3, pay3 G3, A, false, aim0, ok3, fits0 G3 (small_of G3 (by decide)), above3 G3, ?_⟩
  rw [keeps A]
  calc _ ≤ 2⁻¹ + (G3.maxRuns : ℝ≥0∞) * ENNReal.ofReal (2 ^ (-329.2 : ℝ)) := add_le_add hA le_rfl
    _ < 1 := small3
end MoulinHelped.Ablation.Game.Fit
