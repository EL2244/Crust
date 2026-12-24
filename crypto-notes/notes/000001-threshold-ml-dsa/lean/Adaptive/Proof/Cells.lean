import Adaptive.Statement.Cells

noncomputable section
namespace Adaptive.Cells
open Common Classical
open scoped ENNReal

/-- A mean is the sum of its parts over the cells. -/
theorem mean_cells {α I : Type} (p : PMF α) (c : α → I) (F : α → ℝ≥0∞) :
    mean p F = ∑' l, mean p fun a => ind (c a = l) * F a := by
  unfold mean
  rw [ENNReal.tsum_comm]
  congr 1; funext a
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, tsum_eq_single (c a) fun l hl => ind_neg (Ne.symm hl),
    ind_pos rfl, one_mul]

theorem claim : Claim := by
  intro Q α σ τ I R h h' μ μ' cell cell' Open Inv F F' here stays start step h1 last p
  rw [mean_cells _ (fun r => cell r.2), mean_cells _ (fun r => cell' r.2)]
  refine ENNReal.tsum_le_tsum fun l => ?_
  let G : α × σ → ℝ≥0∞ := fun r => ind (cell r.2 = l) * F r
  let G' : α × τ → ℝ≥0∞ := fun r => ind (cell' r.2 = l) * F' r
  have hG : ∀ r, G r ≤ 1 := fun r => by simpa using mul_le_mul' (ind_le_one (cell r.2 = l)) (h1 r)
  have shut : ∀ (p : Prog Q R α) s, ¬ Open l s → mean (lawWith h p s) G = 0 := fun p s hs =>
    le_antisymm (mean_le _ fun r hr => by
      have := lawWith_inv (Inv := fun s => ¬ Open l s) (stays l) p hs r hr
      by_cases z : F r = 0
      · simp [G, z]
      have : cell r.2 ≠ l := fun e => this (e ▸ here r z)
      simp [G, ind_neg this]) (zero_le)
  have run : ∀ (p : Prog Q R α) s t, ¬ Open l s ∨ Inv l s t →
      mean (lawWith h p s) G ≤ mean (lawWith h' p t) G' := by
    intro p
    induction p with
    | ret a =>
      intro s t hs
      by_cases o : Open l s
      · simp only [lawWith, mean_pure, G, G']
        by_cases e : cell s = l
        · by_cases z : F (a, s) = 0
          · simp [z]
          · obtain ⟨c, d⟩ := last a s t (e ▸ hs.resolve_left (not_not.2 o)) z
            rw [ind_pos e, ind_pos (c.trans e)]; simpa using d
        · simp [ind_neg e]
      · rw [shut _ s o]; exact zero_le
    | draw d k ih =>
      intro s t hs
      simp only [lawWith, mean_bind]; exact mean_mono d fun b _ => ih b s t hs
    | ask x k ih =>
      intro s t hs
      by_cases o : Open l s
      · simp only [lawWith, mean_bind]
        have := step l x s t o (hs.resolve_left (not_not.2 o)) (fun r => mean (lawWith h (k r.1) r.2) G)
          (fun r => mean (lawWith h' (k r.1) r.2) G') (fun r => mean_le_one _ hG) fun r r' e => by
            rcases e with e | ⟨e, i⟩
            · rw [shut _ _ e]; exact zero_le
            · rw [← e]; exact ih r.1 r.2 r'.2 (.inr i)
        simpa using this
      · rw [shut _ s o]; exact zero_le
  rw [mean_bind, mean_bind]
  simpa using start l (fun s => mean (lawWith h p s) G) (fun t => mean (lawWith h' p t) G')
    (fun s => mean_le_one _ hG) fun s t e => run p s t e

end Adaptive.Cells
