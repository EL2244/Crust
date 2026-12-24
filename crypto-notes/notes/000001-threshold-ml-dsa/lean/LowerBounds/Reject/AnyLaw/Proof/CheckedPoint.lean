import LowerBounds.Reject.AnyLaw.Statement
import LowerBounds.Reject.Checked.Proof.Variance
import LowerBounds.Reject.Gauss.Proof.Point
/-! # One tuple of responses

A function of independent key parts that is near a function free of part `j`, for each `j`, has a mean near its weighted
mean. -/
noncomputable section
namespace LowerBounds.Reject.AnyLaw.Joint
open MeasureTheory Function Real
open LowerBounds.Reject.Gauss (hell)
open scoped ENNReal NNReal

theorem sq_min_le (a b B : ℝ) : (min a B - min b B) ^ 2 ≤ (a - b) ^ 2 := by
  rw [sq_le_sq]
  simpa using abs_min_sub_min_le_max a B b B

theorem point {T : ℕ} {U : Type} [MeasurableSpace U] (h1 : WeightedMean) (μ : Fin T → Measure U)
    [∀ i, IsProbabilityMeasure (μ i)] {F w : (Fin T → U) → ℝ≥0} {g : Fin T → (Fin T → U) → ℝ} {δ x : ℝ}
    (hF : Measurable F) (hg : ∀ j, Measurable (g j)) (hu : ∀ j u a, g j (update u j a) = g j u) (hδ : 0 < δ)
    (hw : Weight (Measure.pi μ) δ w) (hx0 : 0 < x ∨ T = 0) (hx : 0 ≤ x) (hx1 : x < 1) :
    ∫⁻ u, F u ∂Measure.pi μ ≤ ENNReal.ofReal (1 / (1 - x)) * ∫⁻ u, w u * F u ∂Measure.pi μ +
      ENNReal.ofReal ((1 + 1 / √δ) ^ 2 / x) * ∑ j, ∫⁻ u, ENNReal.ofReal (hell (F u) (g j u)) ∂Measure.pi μ := by
  rcases hx0 with hx0 | rfl
  swap
  · refine le_trans ?_ le_self_add
    have e : ∀ u, F u = F default := fun u => congrArg F (Subsingleton.elim _ _)
    simp_rw [e]
    rw [lintegral_mul_const _ hw.1.coe_nnreal_ennreal, hw.2.2, lintegral_const, measure_univ, mul_one, one_mul]
    exact le_mul_of_one_le_left' (ENNReal.one_le_ofReal.2 ((one_le_div (by linarith)).2 (by linarith)))
  have mono : Monotone fun (n : ℕ) (u : Fin T → U) => ((min (F u) (n ^ 2) : ℝ≥0) : ℝ≥0∞) := fun m n h u => by
    dsimp only
    gcongr
  have sup : ∀ u, (F u : ℝ≥0∞) = ⨆ n : ℕ, ((min (F u) (n ^ 2) : ℝ≥0) : ℝ≥0∞) := fun u => by
    refine le_antisymm ?_ (iSup_le fun n => ENNReal.coe_le_coe.2 (min_le_left _ _))
    obtain ⟨n, hn⟩ := exists_nat_ge (F u)
    refine le_iSup_of_le n (ENNReal.coe_le_coe.2 (le_min le_rfl (hn.trans ?_)))
    exact_mod_cast Nat.le_self_pow two_ne_zero n
  have hm : ∀ n : ℕ, Measurable fun u => (min (F u) (n ^ 2) : ℝ≥0) := fun n => hF.min measurable_const
  rw [lintegral_congr sup, lintegral_iSup (fun n => (hm n).coe_nnreal_ennreal) mono]
  refine iSup_le fun n => ?_
  have root : ∀ u, √((min (F u) (n ^ 2) : ℝ≥0) : ℝ) = min √(F u : ℝ) n := fun u => by
    rw [NNReal.coe_min, Real.sqrt_monotone.map_min]; simp
  obtain ⟨c, hc, h⟩ := Checked.efron_stein μ (B := n) (f := fun u => min √(F u : ℝ) n)
    (g := fun j u => min √(g j u) n) (by fun_prop) (fun j => by have := hg j; fun_prop)
    (fun u => ⟨le_min (sqrt_nonneg _) n.cast_nonneg, min_le_right _ _⟩) fun j u a => by simp only [hu]
  refine (h1 _ (Measure.pi μ) (fun u => min (F u) (n ^ 2)) w (NNReal.mk (c ^ 2) (sq_nonneg c)) δ x (hm n) hδ hw hx0 hx1).trans
    (add_le_add (mul_le_mul_right (lintegral_mono fun u => ?_) _) (mul_le_mul_right (le_trans ?_ (h.trans ?_)) _))
  · exact mul_le_mul_right (ENNReal.coe_le_coe.2 (min_le_left _ _)) _
  · refine le_of_eq (lintegral_congr fun u => ?_)
    rw [hell, root, NNReal.coe_mk, sqrt_sq hc]
  · exact Finset.sum_le_sum fun j _ => lintegral_mono fun u => ENNReal.ofReal_le_ofReal (sq_min_le _ _ _)

end LowerBounds.Reject.AnyLaw.Joint
