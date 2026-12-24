import Glaze.Game.Quantum.At228.Proof.Argument.Plan
/-! # The parts give lemma P -/
noncomputable section
namespace Glaze.Game.At228.Argument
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

theorem rows_add : (1 : ℝ) / 2 ^ 256 + 27 / 32 / 2 ^ 229 ≤ 1 / 2 ^ (229.2 : ℝ) := by
  have h : (2 : ℝ) ^ (229.2 : ℝ) ≤ 1.15 * 2 ^ 229 := by
    refine le_of_pow_le_pow_left₀ (n := 5) (by norm_num) (by positivity) ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), show (229.2 : ℝ) * (5 : ℕ) = (1146 : ℕ) by norm_num, Real.rpow_natCast, mul_pow, ← pow_mul,
      show 1146 = 1 + 229 * 5 from rfl, pow_add]
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  exact le_trans (by norm_num) (one_div_le_one_div_of_le (by positivity) h)

theorem lemmaP_of (hA : Salts) (hB : Hides) (hC : Boards) (hD : Agrees) : LemmaP := by
  intro Γ C cap q m D row hq hm
  have a := hA Γ C cap q m D row hq hm
  have b := hB Γ C cap q m D row hq hm
  have c := hC Γ C cap q m D row hq hm
  have d := hD Γ C cap q m D row hq hm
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

end Glaze.Game.At228.Argument
