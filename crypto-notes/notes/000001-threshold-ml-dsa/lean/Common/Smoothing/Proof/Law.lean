import Common.Smoothing.Proof.DualLattice
/-! # Coset sums as probabilities -/
namespace Common.Smoothing
open Real Finset Matrix MeasureTheory
open scoped ENNReal

set_option linter.unusedSectionVars false
variable {κ ι : Type} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]

/-- The weight of an integer vector. -/
noncomputable def wt (v μ : ι → ℝ) (x : ι → ℤ) : ℝ := ∏ i, N (v i) ((x i : ℝ) - μ i)

theorem wt_nonneg (v μ : ι → ℝ) (x : ι → ℤ) : 0 ≤ wt v μ x :=
  Finset.prod_nonneg fun _ _ => cs_N_nonneg _ _

theorem summable_wt {v : ι → ℝ} (hv : ∀ i, 0 < v i) (μ : ι → ℝ) : Summable (wt v μ) :=
  summable_pi_prod (g := fun i n => N (v i) ((n : ℝ) - μ i))
    (fun _ _ => cs_N_nonneg _ _) fun i => summable_N (hv i) (μ i)

theorem tsum_wt_pos {v : ι → ℝ} (hv : ∀ i, 0 < v i) (μ : ι → ℝ) : 0 < ∑' x, wt v μ x := by
  refine (summable_wt hv μ).tsum_pos (wt_nonneg v μ) 0 (Finset.prod_pos fun i _ => ?_)
  have := hv i
  unfold N
  positivity

/-- The discrete Gaussian on `ℤ^ι` with variances `v` and centre `μ`. -/
noncomputable def dGauss {v : ι → ℝ} (hv : ∀ i, 0 < v i) (μ : ι → ℝ) : PMF (ι → ℤ) :=
  ⟨fun x => ENNReal.ofReal (wt v μ x / ∑' y, wt v μ y), by
    have hT := tsum_wt_pos hv μ
    have h := ENNReal.ofReal_tsum_of_nonneg (f := fun x => wt v μ x / ∑' y, wt v μ y)
      (fun x => div_nonneg (wt_nonneg v μ x) hT.le) ((summable_wt hv μ).div_const _)
    rw [tsum_div_const, div_self hT.ne', ENNReal.ofReal_one] at h
    rw [h]
    exact ENNReal.summable.hasSum⟩

theorem dGauss_apply {v : ι → ℝ} (hv : ∀ i, 0 < v i) (μ : ι → ℝ) (x : ι → ℤ) :
    dGauss hv μ x = ENNReal.ofReal (wt v μ x / ∑' y, wt v μ y) := rfl

theorem map_apply_eq (M : Matrix κ ι Fq) {v : ι → ℝ} (hv : ∀ i, 0 < v i) (μ : ι → ℝ)
    (P : PMF (ι → ℤ)) (hP : ∀ x, P x = ENNReal.ofReal (wt v μ x / ∑' y, wt v μ y)) (w : κ → Fq) :
    P.map (fun x => M *ᵥ red x) w =
      ENNReal.ofReal (cosetSum M v μ w / ∑ w', cosetSum M v μ w') := by
  classical
  have hT := tsum_wt_pos hv μ
  have h0 : ∀ x : ι → ℤ, 0 ≤ (if M *ᵥ red x = w then wt v μ x else 0) := fun x => by
    split_ifs
    · exact wt_nonneg v μ x
    · exact le_rfl
  have hs : Summable fun x : ι → ℤ => if M *ᵥ red x = w then wt v μ x else 0 := by
    refine Summable.of_nonneg_of_le h0 (fun x => ?_) (summable_wt hv μ)
    split_ifs
    · exact le_rfl
    · exact wt_nonneg v μ x
  have e1 : cosetSum M v μ w = ∑' x : ι → ℤ, if M *ᵥ red x = w then wt v μ x else 0 := by
    unfold cosetSum wt
    congr
  have e2 : ∑ w', cosetSum M v μ w' = ∑' y, wt v μ y := sum_cosetSum M hv μ
  rw [e1, e2, ← tsum_div_const,
    ENNReal.ofReal_tsum_of_nonneg (fun x => div_nonneg (h0 x) hT.le) (hs.div_const _),
    PMF.map_apply]
  refine tsum_congr fun x => ?_
  by_cases hx : M *ᵥ red x = w
  · rw [if_pos hx.symm, if_pos hx, hP]
  · rw [if_neg (fun h => hx h.symm), if_neg hx, zero_div, ENNReal.ofReal_zero]

end Common.Smoothing
