import Ml87.Glaze.Centred.Game.Proof.Argument.Plan
-- A copy of `Glaze.Centred.Game.Proof.Argument.Top` at the constants of ML-DSA-87.
/-! # The parts give lemma P -/
noncomputable section
namespace Glaze.Game.Argument
open Common hiding Vec
open Classical
variable {Γ : Setting}

theorem two_split (C : Finset (Party Γ.ρ)) (cap : ℕ) (D) {E E₁ E₂ : Prop → Two' Γ → Prop} (h : ∀ a s, E a s → E₁ a s ∨ E₂ a s) :
    two C cap D E ≤ two C cap D E₁ + two C cap D E₂ :=
  Env.pr_le_add_of_imp _ _ fun r _ => h r.1 r.2.2
theorem two_disjoint (C : Finset (Party Γ.ρ)) (cap : ℕ) (D) {E E₁ E₂ : Prop → Two' Γ → Prop} (h₁ : ∀ a s, E₁ a s → E a s)
    (h₂ : ∀ a s, E₂ a s → E a s) (h : ∀ a s, E₁ a s → ¬ E₂ a s) : two C cap D E₁ + two C cap D E₂ ≤ two C cap D E := by
  unfold two chance Env.Pr
  simp only [Env.law_map, ← mean_ind_true, mean_map]
  rw [← ENNReal.toReal_add (mean_ind_ne_top _ _) (mean_ind_ne_top _ _), ← mean_add]
  refine ENNReal.toReal_mono (mean_ind_ne_top _ _) (mean_mono _ fun r _ => ?_)
  by_cases a : E₁ r.1 r.2.2
  · rw [ind_neg (h _ _ a), add_zero]; exact ind_mono (h₁ _ _)
  · rw [ind_neg a, zero_add]; exact ind_mono (h₂ _ _)

theorem rows_add : (1 : ℝ) / 2 ^ 192 + 1 / 2 ^ 198 ≤ 1 / 2 ^ (191.9 : ℝ) := by
  have e : (2 : ℝ) ^ (191.9 : ℝ) = 2 ^ 192 / 2 ^ (0.1 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_sub two_pos]; norm_num
  have h : (65 / 64 : ℝ) ≤ 2 ^ (0.1 : ℝ) := by
    have : ((65 / 64 : ℝ) ^ (10 : ℕ)) ^ (0.1 : ℝ) ≤ 2 ^ (0.1 : ℝ) := Real.rpow_le_rpow (by positivity) (by norm_num) (by norm_num)
    rwa [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), show ((10 : ℕ) : ℝ) * 0.1 = 1 by norm_num, Real.rpow_one] at this
  rw [e, one_div_div, le_div_iff₀ (by positivity)]
  refine le_trans (le_of_eq ?_) h
  norm_num

theorem lemmaP_of (hA : Salts) (hB : Hides) (hC : Boards) (hD : Agrees) : LemmaP := by
  intro Γ C cap q m D row sized hq hm
  have a := hA Γ C cap q m D row hq hm
  have b := hB Γ C cap q m D row hq hm
  have c := hC Γ C cap q m D row hq hm
  have d := hD Γ C cap q m D row hq hm sized
  have s := two_split C cap D (E := fun a s => a ∧ ¬ s.1.overLeaf ∧ ¬ s.1.overTop) (E₁ := fun a s => a ∧ ¬ s.2.differs)
    (E₂ := fun _ s => s.2.differs ∧ ¬ s.1.overLeaf ∧ ¬ s.1.overTop) fun _ _ => by tauto
  have u := two_disjoint C cap D (E := fun _ s => (s.2.differs ∨ s.1.overTop) ∧ ¬ s.1.overLeaf)
    (E₁ := fun _ s => s.2.differs ∧ ¬ s.1.overLeaf ∧ ¬ s.1.overTop) (E₂ := fun _ s => s.1.overTop ∧ ¬ s.1.overLeaf)
    (fun _ _ => by tauto) (fun _ _ => by tauto) fun _ _ => by tauto
  have r := mul_le_mul_of_nonneg_left rows_add (Nat.cast_nonneg (α := ℝ) (argumentCalls q m cap))
  simp only [mul_add, mul_one_div] at r
  show zero C cap D ≤ three C cap D + argumentLoss _
  unfold argumentLoss
  linarith

end Glaze.Game.Argument
