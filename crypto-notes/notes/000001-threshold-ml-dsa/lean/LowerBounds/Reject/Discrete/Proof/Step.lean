import LowerBounds.Reject.Discrete.Proof.Dither
import LowerBounds.Reject.Gauss.Proof.Step
/-! # One step of the chain on the integers

Fix a play in which party `j` is honest. Averaging over the other parties' states gives a test of `j`'s state alone,
whose largest value a corrupt `j` can nearly reach by redrawing its state. -/
noncomputable section
namespace LowerBounds.Reject.Discrete
open MeasureTheory ProbabilityTheory Real Set Function Common Gauss
open scoped ENNReal NNReal

variable {T R n : ℕ} {D : Type} (M : Model T R n D) (j : Fin T) (d : D)

namespace Model

instance : IsProbabilityMeasure (M.stateDist j) := by unfold stateDist; infer_instance

theorem allowed_honest : M.Allowed j honest := fun _ => by simp [honest]

/-- A mean over party `j`'s state, written as a sum over its key part and response. -/
theorem lintegral_stateDist (f : State R n → ℝ≥0∞) :
    ∫⁻ s, f s ∂M.stateDist j =
      ∫⁻ u, ∑' z, gaussVec n (M.piece j) {z - M.mul d u} * f (u, z - M.mul d u) ∂M.keyDist j := by
  rw [stateDist, lintegral_prod _ (measurable_of_countable f).aemeasurable]
  refine lintegral_congr fun u => ?_
  rw [lintegral_countable', ← (Equiv.subRight (M.mul d u)).tsum_eq]
  exact tsum_congr fun z => mul_comm _ _

variable {M} {B : Fin T → Strategy R n D}

/-- The chance of a pass given party `j`'s state, averaged over the other parties' states. -/
def given (M : Model T R n D) (B : Fin T → Strategy R n D) (j : Fin T) (d : D) (s : State R n) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (M.acc d (update x j s)) ∂M.playDist B d

/-- Its largest value. -/
def best (M : Model T R n D) (B : Fin T → Strategy R n D) (j : Fin T) (d : D) : ℝ≥0∞ :=
  essSup (M.given B j d) (M.stateDist j)

theorem prob_cond (hB : ∀ i, M.Allowed i (B i)) (i : Fin T) : IsProbabilityMeasure (M.stateDist i)[|B i d] :=
  cond_isProbabilityMeasure (hB i d)

theorem prob_play (hB : ∀ i, M.Allowed i (B i)) : IsProbabilityMeasure (M.playDist B d) := by
  have := prob_cond d hB
  unfold playDist; infer_instance

theorem given_le_one (ht : M.TestOk) (hB : ∀ i, M.Allowed i (B i)) (s : State R n) : M.given B j d s ≤ 1 := by
  have := prob_play d hB
  refine (lintegral_mono fun x => ENNReal.ofReal_le_one.2 (ht d _).2).trans (by simp)

theorem pass_update (hB : ∀ i, M.Allowed i (B i)) {y : Strategy R n D} (hy : M.Allowed j y) :
    ∫⁻ x, ENNReal.ofReal (M.acc d x) ∂M.playDist (update B j y) d =
      ∫⁻ s, M.given B j d s ∂(M.stateDist j)[|y d] := by
  have := prob_cond d hB
  have : IsProbabilityMeasure (M.stateDist j)[|y d] := cond_isProbabilityMeasure (hy d)
  have e : (fun i => (M.stateDist i)[|update B j y i d]) =
      update (fun i => (M.stateDist i)[|B i d]) j (M.stateDist j)[|y d] := by
    funext i
    by_cases h : i = j
    · subst h; simp only [update_self]
    · simp only [update_of_ne h]
  rw [playDist, e, lintegral_update _ j _ (measurable_of_countable _)]; rfl

theorem pass_le_one (ht : M.TestOk) (hB : ∀ i, M.Allowed i (B i)) : M.pass B ≤ 1 := by
  refine (ENNReal.tsum_le_tsum fun d => mul_le_of_le_one_right' ?_).trans M.data.tsum_coe.le
  have := prob_play d hB
  exact (lintegral_mono fun x => ENNReal.ofReal_le_one.2 (ht d _).2).trans (by simp)

/-- A corrupt party nearly reaches `best` by redrawing its state. -/
theorem reach_best (ht : M.TestOk) (hB : ∀ i, M.Allowed i (B i)) {δ : ℝ≥0∞} (hδ : δ ≠ 0) :
    ∃ y, M.Allowed j y ∧ mean M.data (M.best B j) ≤ M.pass (update B j y) + δ := by
  have hy : M.Allowed j fun d => {s | M.best B j d ≤ M.given B j d s + δ} := fun d h0 => by
    have hae : ∀ᵐ s ∂M.stateDist j, M.given B j d s + δ < M.best B j d := by
      rw [ae_iff]; simpa only [not_lt] using h0
    have h1 : M.best B j d ≤ M.best B j d - δ :=
      essSup_le_of_ae_le _ (hae.mono fun s hs =>
        ENNReal.le_sub_of_add_le_right (ne_top_of_lt (le_add_self.trans_lt hs)) hs.le)
    have h2 : M.best B j d ≤ 1 := essSup_le_of_ae_le _ (ae_of_all _ (given_le_one j d ht hB))
    obtain ⟨s, hs⟩ := hae.exists
    exact (ENNReal.sub_lt_self (ne_top_of_le_ne_top ENNReal.one_ne_top h2) (ne_zero_of_lt hs) hδ).not_ge h1
  refine ⟨_, hy, ?_⟩
  have e : δ = ∑' d, M.data d * δ := by rw [ENNReal.tsum_mul_right, M.data.tsum_coe, one_mul]
  rw [pass, mean, mean]
  conv_rhs => rw [e, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun d => ?_
  rw [← mul_add, ← e, pass_update j d hB hy]
  refine mul_le_mul_right ?_ _
  have : IsProbabilityMeasure (M.stateDist j)[|{s | M.best B j d ≤ M.given B j d s + δ}] :=
    cond_isProbabilityMeasure (hy d)
  calc M.best B j d = ∫⁻ _, M.best B j d ∂(M.stateDist j)[|{s | M.best B j d ≤ M.given B j d s + δ}] := by simp
    _ ≤ ∫⁻ s, M.given B j d s + δ ∂(M.stateDist j)[|{s | M.best B j d ≤ M.given B j d s + δ}] :=
        lintegral_mono_ae (ae_cond_mem (Set.to_countable _).measurableSet)
    _ = _ := by rw [lintegral_add_right _ measurable_const]; simp

theorem mean_passMass (z u : Vec R n) : ∫⁻ x, ENNReal.ofReal (M.passMass j d x u z) ∂M.playDist B d =
    gaussVec n (M.piece j) {z - M.mul d u} * M.given B j d (u, z - M.mul d u) := by
  simp only [passMass, ENNReal.ofReal_mul measureReal_nonneg, ofReal_measureReal (measure_ne_top _ _)]
  exact lintegral_const_mul' _ _ (measure_ne_top _ _)

theorem given_le_best (h : M.PiecesOk) {u : Vec R n} (hu : M.keyDist j {u} ≠ 0) (y : Vec R n) :
    M.given B j d (u, y) ≤ M.best B j d := by
  refine ae_iff_of_countable.1 (ENNReal.ae_le_essSup (μ := M.stateDist j) _) _ ?_
  rw [stateDist, ← Set.singleton_prod_singleton, Measure.prod_prod]
  exact mul_ne_zero hu (gaussVec_ne (fun r => (show 0 < M.piece j r by linarith [h.2.1 j r]).ne') _)

/-- The bound for one party inside a play. -/
theorem step (h : M.PiecesOk) {a lam : ℝ} (hone : M.OneParty j a lam) (hB : ∀ i, M.Allowed i (B i))
    (hj : B j = honest) (G : D → (Fin T → State R n) → Vec R n → ℝ) :
    M.pass B ≤ ENNReal.ofReal a * mean M.data (M.best B j) + ENNReal.ofReal lam * M.simError j B G := by
  rw [pass, simError, mean, mean, mean, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun d => ?_
  rw [mul_left_comm _ (M.data d), mul_left_comm _ (M.data d), ← mul_add]
  refine mul_le_mul_right ?_ _
  have := prob_play d hB
  have e1 := pass_update j d hB (M.allowed_honest j)
  rw [← hj, update_eq_self, hj] at e1
  have e2 : ∫⁻ x, ENNReal.ofReal (M.acc d x) ∂M.playDist B d =
      ∫⁻ u, ∑' z, ∫⁻ x, ENNReal.ofReal (M.passMass j d x u z) ∂M.playDist B d ∂M.keyDist j := by
    simp_rw [mean_passMass]
    rw [e1, ← M.lintegral_stateDist j d]; simp [honest]
  have e3 : ∫⁻ x, ∫⁻ u, ∑' z, ENNReal.ofReal (hell (M.passMass j d x u z) (G d x z))
        ∂M.keyDist j ∂M.playDist B d =
      ∫⁻ u, ∑' z, ∫⁻ x, ENNReal.ofReal (hell (M.passMass j d x u z) (G d x z)) ∂M.playDist B d
        ∂M.keyDist j := by
    rw [lintegral_lintegral_swap (measurable_of_countable _).aemeasurable]
    exact lintegral_congr fun u => lintegral_tsum fun z => (measurable_of_countable _).aemeasurable
  rw [e2, e3]
  refine hone d _ _
    (fun z => ∫⁻ x, ENNReal.ofReal (G d x z) ∂M.playDist B d) _
    (fun z u => sqrt_mix _ (measurable_of_countable _) (measurable_of_countable _)) (fun z u => ?_) fun z u hu => ?_
  · simp_rw [hell_comm _ (G d _ z)]
    exact sqrt_mix _ (measurable_of_countable _) (measurable_of_countable _)
  · rw [mean_passMass, mul_comm (M.best B j d)]
    exact mul_le_mul_right (given_le_best j d h hu _) _

end Model
end LowerBounds.Reject.Discrete
