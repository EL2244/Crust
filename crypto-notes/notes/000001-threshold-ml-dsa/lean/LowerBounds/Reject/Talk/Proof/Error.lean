import LowerBounds.Reject.Talk.Statement
import LowerBounds.Reject.Gauss.Proof.Local
/-! # The error at fixed data, and the mean over the data -/
noncomputable section
namespace LowerBounds.Reject.Talk
open MeasureTheory ProbabilityTheory Real Function Finset
open LowerBounds.Reject.Gauss (Vec State hell Weights level gain discount rarity)
open scoped ENNReal NNReal

variable {T R n J : ℕ} {D Ω Msg : Type} [MeasurableSpace D] [MeasurableSpace Ω]

namespace Setting
variable (S : Setting T R n J D Ω)

/-- The error of a simulation at the data `d`. -/
def errorAt {V : Type} (j : Fin T) (chance : D → (Fin T → Hold R n Ω) → V → Fin J → State R n → ℝ≥0∞)
    (G : V → Fin J → D × (Fin T → Hold R n Ω) × Vec R n → ℝ) (d : D) : ℝ≥0∞ :=
  ∫⁻ x, ∫⁻ u, ∑' v, ∑ k, ∫⁻ z,
    ENNReal.ofReal (hell (S.density j (S.chal d k) (chance d x v k) u z) (G v k (d, x, z)))
      ∂volume ∂S.gauss.keyDist j ∂S.play

variable {S}

theorem prob_play (h : S.Ok) : IsProbabilityMeasure S.play := by
  have := h.2.1
  unfold play; infer_instance

theorem measurable_errorAt {V : Type} [Countable V] (h : S.Ok) (j : Fin T)
    {chance : D → (Fin T → Hold R n Ω) → V → Fin J → State R n → ℝ≥0∞}
    (hc : ∀ v k, Measurable fun p : D × (Fin T → Hold R n Ω) × State R n => chance p.1 p.2.1 v k p.2.2)
    {G : V → Fin J → D × (Fin T → Hold R n Ω) × Vec R n → ℝ} (hG : ∀ v k, Measurable (G v k)) :
    Measurable (S.errorAt j chance G) := by
  have := prob_play h
  have hm : ∀ k, Measurable fun q : ((D × (Fin T → Hold R n Ω)) × Vec R n) × Vec R n =>
      q.2 - S.gauss.mul (S.chal q.1.1.1 k) q.1.2 := fun k => measurable_snd.sub <|
    Measurable.of_eval fun rk => Finset.measurable_sum _ fun b _ =>
      ((h.2.2 k rk.2 b).comp measurable_fst.fst.fst).mul ((measurable_pi_apply (rk.1, b)).comp measurable_fst.snd)
  have h0 : ∀ v k, Measurable fun q : ((D × (Fin T → Hold R n Ω)) × Vec R n) × Vec R n => ENNReal.ofReal
      (hell (S.density j (S.chal q.1.1.1 k) (chance q.1.1.1 q.1.1.2 v k) q.1.2 q.2) (G v k (q.1.1.1, q.1.1.2, q.2))) :=
    fun v k => by
      have a1 : Measurable fun q : ((D × (Fin T → Hold R n Ω)) × Vec R n) × Vec R n =>
          (q.1.1.1, q.1.1.2, (q.1.2, q.2 - S.gauss.mul (S.chal q.1.1.1 k) q.1.2)) :=
        measurable_fst.fst.fst.prodMk (measurable_fst.fst.snd.prodMk (measurable_fst.snd.prodMk (hm k)))
      have a2 : Measurable fun q : ((D × (Fin T → Hold R n Ω)) × Vec R n) × Vec R n => (q.1.1.1, q.1.1.2, q.2) :=
        measurable_fst.fst.fst.prodMk (measurable_fst.fst.snd.prodMk measurable_snd)
      exact Gauss.measurable_hell
        (((S.gauss.measurable_pieceDensity j).comp (hm k)).mul ((hc v k).comp a1).ennreal_toReal) ((hG v k).comp a2)
  have h1 : Measurable fun q : (D × (Fin T → Hold R n Ω)) × Vec R n => ∑' v, ∑ k, ∫⁻ z, ENNReal.ofReal
      (hell (S.density j (S.chal q.1.1 k) (chance q.1.1 q.1.2 v k) q.2 z) (G v k (q.1.1, q.1.2, z))) :=
    Measurable.tsum fun v => Finset.measurable_sum _ fun k _ => (h0 v k).lintegral_prod_right'
  have h2 : Measurable fun q : D × (Fin T → Hold R n Ω) => ∫⁻ u, ∑' v, ∑ k, ∫⁻ z, ENNReal.ofReal
      (hell (S.density j (S.chal q.1 k) (chance q.1 q.2 v k) u z) (G v k (q.1, q.2, z))) ∂volume ∂S.gauss.keyDist j :=
    h1.lintegral_prod_right'
  exact h2.lintegral_prod_right'

end Setting

/-- A bound at each value of the data, up to the errors of the parties in `B`, gives a bound on the mean. -/
theorem mean_le (μ : Measure D) [IsProbabilityMeasure μ] (B : Finset (Fin T)) {p : D → ℝ≥0∞} (hp : ∀ d, p d ≤ 1)
    {err : Fin T → D → ℝ≥0∞} (hm : ∀ j ∈ B, Measurable (err j)) {b lam ε : ℝ} (hb : 0 ≤ b) (hlam : 0 ≤ lam) (hε : 0 ≤ ε)
    (hB : #B * (lam * ε) < 1) (hd : ∀ d, p d ≤ ENNReal.ofReal b + ∑ j ∈ B, ENNReal.ofReal lam * err j d)
    (he : ∀ j ∈ B, ∫⁻ d, err j d ∂μ ≤ ENNReal.ofReal ε * ∫⁻ d, p d ∂μ) :
    ∫⁻ d, p d ∂μ ≤ ENNReal.ofReal (b / (1 - #B * (lam * ε))) := by
  have h1 : ∫⁻ d, p d ∂μ ≤ 1 := (lintegral_mono hp).trans (by simp)
  have main : ∫⁻ d, p d ∂μ ≤ ENNReal.ofReal b + ENNReal.ofReal (#B * (lam * ε)) * ∫⁻ d, p d ∂μ := by
    calc ∫⁻ d, p d ∂μ ≤ ∫⁻ d, ENNReal.ofReal b + ∑ j ∈ B, ENNReal.ofReal lam * err j d ∂μ := lintegral_mono hd
      _ = ENNReal.ofReal b + ∑ j ∈ B, ENNReal.ofReal lam * ∫⁻ d, err j d ∂μ := by
          rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
            lintegral_finsetSum _ fun j hj => (hm j hj).const_mul _]
          exact congrArg _ (sum_congr rfl fun j hj => lintegral_const_mul _ (hm j hj))
      _ ≤ ENNReal.ofReal b + ∑ _j ∈ B, ENNReal.ofReal lam * (ENNReal.ofReal ε * ∫⁻ d, p d ∂μ) := by
          gcongr with j hj; exact he j hj
      _ = _ := by
          rw [sum_const, nsmul_eq_mul, ← mul_assoc, ← mul_assoc, mul_assoc (#B : ℝ≥0∞),
            ← ENNReal.ofReal_mul hlam, ENNReal.ofReal_mul (Nat.cast_nonneg #B), ENNReal.ofReal_natCast]
  have fin : ∫⁻ d, p d ∂μ ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top h1
  have hp0 := (∫⁻ d, p d ∂μ).toReal_nonneg
  rw [← ENNReal.ofReal_toReal fin, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity)] at main
  rw [← ENNReal.ofReal_toReal fin]
  refine ENNReal.ofReal_le_ofReal ((le_div_iff₀ (sub_pos.2 hB)).2 ?_)
  linarith

end LowerBounds.Reject.Talk
