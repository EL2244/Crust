import LowerBounds.Reject.Gauss.Proof.OneParty
/-! # One step of the chain

Fix a play in which party `j` is honest. Averaging over the other parties' states gives a test of `j`'s state alone,
whose largest value `best` a corrupt `j` can nearly reach by redrawing its state. The bound for one party then compares
the chance of a pass with `j` honest to the chance with `j` corrupt. -/
noncomputable section
namespace LowerBounds.Reject.Gauss
open MeasureTheory ProbabilityTheory Real Set Function Common
open scoped ENNReal NNReal

theorem swap_three {X U Z : Type*} [MeasurableSpace X] [MeasurableSpace U] [MeasurableSpace Z] (μ : Measure X)
    (ν : Measure U) (ξ : Measure Z) [SFinite μ] [SFinite ν] [SFinite ξ] {h : X → U → Z → ℝ≥0∞}
    (hh : Measurable fun p : (X × U) × Z => h p.1.1 p.1.2 p.2) :
    ∫⁻ x, ∫⁻ u, ∫⁻ z, h x u z ∂ξ ∂ν ∂μ = ∫⁻ z, ∫⁻ u, ∫⁻ x, h x u z ∂μ ∂ν ∂ξ := by
  have h1 : Measurable fun p : X × U => ∫⁻ z, h p.1 p.2 z ∂ξ := hh.lintegral_prod_right'
  have h2 : Measurable fun p : (U × Z) × X => h p.2 p.1.1 p.1.2 :=
    hh.comp ((measurable_snd.prodMk measurable_fst.fst).prodMk measurable_fst.snd)
  have h3 : Measurable fun p : U × Z => ∫⁻ x, h x p.1 p.2 ∂μ := h2.lintegral_prod_right'
  refine (lintegral_lintegral_swap (f := fun x u => ∫⁻ z, h x u z ∂ξ) h1.aemeasurable).trans
    (Eq.trans ?_ (lintegral_lintegral_swap (f := fun u z => ∫⁻ x, h x u z ∂μ) h3.aemeasurable))
  refine lintegral_congr fun u => lintegral_lintegral_swap (f := fun x z => h x u z) (Measurable.aemeasurable ?_)
  exact hh.comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)

theorem lintegral_pi_prod {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)] {f : ∀ i, X i → ℝ≥0∞} (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x, ∏ i, f i (x i) ∂Measure.pi μ = ∏ i, ∫⁻ a, f i a ∂μ i := by
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun _ (fun i (x : ∀ i, X i) => f i (x i))
    (iIndepFun_pi fun i => (hf i).aemeasurable) fun i => (hf i).comp (measurable_pi_apply i)]
  exact Finset.prod_congr rfl fun i _ => (measurePreserving_eval μ i).lintegral_comp (hf i)

variable {T R n : ℕ} {D : Type} (M : Model T R n D) (j : Fin T) (d : D)

namespace Model

theorem allowed_honest : M.Allowed j honest := fun _ => ⟨MeasurableSet.univ, by simp [honest]⟩

theorem measurable_back : Measurable fun p : Vec R n × Vec R n => (p.2, p.1 - M.mul d p.2) :=
  measurable_snd.prodMk (measurable_fst.sub ((M.measurable_mul d).comp measurable_snd))

/-- A mean over party `j`'s state, written as an integral over its response and key part. -/
theorem lintegral_stateDist (h : M.PiecesOk) {f : State R n → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ s, f s ∂M.stateDist j =
      ∫⁻ z, ∫⁻ u, ENNReal.ofReal (M.pieceDensity j (z - M.mul d u)) * f (u, z - M.mul d u) ∂M.keyDist j := by
  have hb := M.measurable_back d
  have hm : Measurable fun p : Vec R n × Vec R n =>
      ENNReal.ofReal (M.pieceDensity j (p.1 - M.mul d p.2)) * f (p.2, p.1 - M.mul d p.2) :=
    ((M.measurable_pieceDensity j).comp hb.snd).ennreal_ofReal.mul (hf.comp hb)
  rw [lintegral_lintegral_swap hm.aemeasurable, stateDist, lintegral_prod _ hf.aemeasurable]
  refine lintegral_congr fun u => ?_
  rw [M.lintegral_pieceDist j h (f := fun y => f (u, y)) (hf.comp measurable_prodMk_left)]
  exact (lintegral_sub_right_eq_self (fun y => ENNReal.ofReal (M.pieceDensity j y) * f (u, y)) (M.mul d u)).symm

variable {M} {B : Fin T → Strategy R n D}

/-- The chance of a pass given party `j`'s state, averaged over the other parties' states. -/
def given (M : Model T R n D) (B : Fin T → Strategy R n D) (j : Fin T) (d : D) (s : State R n) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (M.acc d (update x j s)) ∂M.playDist B d

/-- Its largest value, up to sets of states of chance 0. -/
def best (M : Model T R n D) (B : Fin T → Strategy R n D) (j : Fin T) (d : D) : ℝ≥0∞ :=
  essSup (M.given B j d) (M.stateDist j)

theorem playDist_honest (d : D) : M.playDist (fun _ => honest) d = Measure.pi M.stateDist := by
  simp [playDist, honest]

theorem prob_cond (hB : ∀ i, M.Allowed i (B i)) (i : Fin T) : IsProbabilityMeasure (M.stateDist i)[|B i d] :=
  cond_isProbabilityMeasure (hB i d).2

theorem prob_play (hB : ∀ i, M.Allowed i (B i)) : IsProbabilityMeasure (M.playDist B d) := by
  have := prob_cond d hB
  unfold playDist; infer_instance

theorem measurable_given (ht : M.TestOk) (hB : ∀ i, M.Allowed i (B i)) : Measurable (M.given B j d) := by
  have := prob_play d hB
  exact (((ht d).1.comp measurable_update').ennreal_ofReal).lintegral_prod_left'

theorem given_le_one (ht : M.TestOk) (hB : ∀ i, M.Allowed i (B i)) (s : State R n) : M.given B j d s ≤ 1 := by
  have := prob_play d hB
  refine (lintegral_mono fun x => ENNReal.ofReal_le_one.2 ((ht d).2 _).2).trans (by simp)

theorem pass_update (ht : M.TestOk) (hB : ∀ i, M.Allowed i (B i)) {y : Strategy R n D} (hy : M.Allowed j y) :
    ∫⁻ x, ENNReal.ofReal (M.acc d x) ∂M.playDist (update B j y) d =
      ∫⁻ s, M.given B j d s ∂(M.stateDist j)[|y d] := by
  have := prob_cond d hB
  have : IsProbabilityMeasure (M.stateDist j)[|y d] := cond_isProbabilityMeasure (hy d).2
  have e : (fun i => (M.stateDist i)[|update B j y i d]) =
      update (fun i => (M.stateDist i)[|B i d]) j (M.stateDist j)[|y d] := by
    funext i
    by_cases h : i = j
    · subst h; simp only [update_self]
    · simp only [update_of_ne h]
  rw [playDist, e, lintegral_update _ j _ (ht d).1.ennreal_ofReal]; rfl

theorem pass_le_one (ht : M.TestOk) (hB : ∀ i, M.Allowed i (B i)) : M.pass B ≤ 1 := by
  refine (ENNReal.tsum_le_tsum fun d => mul_le_of_le_one_right' ?_).trans M.data.tsum_coe.le
  have := prob_play d hB
  exact (lintegral_mono fun x => ENNReal.ofReal_le_one.2 ((ht d).2 _).2).trans (by simp)

/-- A corrupt party nearly reaches `best` by redrawing its state. -/
theorem reach_best (ht : M.TestOk) (hB : ∀ i, M.Allowed i (B i)) {δ : ℝ≥0∞} (hδ : δ ≠ 0) :
    ∃ y, M.Allowed j y ∧ mean M.data (M.best B j) ≤ M.pass (update B j y) + δ := by
  have hg := fun d => measurable_given j d ht hB
  have hy : M.Allowed j fun d => {s | M.best B j d ≤ M.given B j d s + δ} := fun d => by
    refine ⟨measurableSet_le measurable_const ((hg d).add_const δ), fun h0 => ?_⟩
    have hae : ∀ᵐ s ∂M.stateDist j, M.given B j d s + δ < M.best B j d := by
      rw [ae_iff]; simpa only [not_lt] using h0
    have h1 : M.best B j d ≤ M.best B j d - δ :=
      essSup_le_of_ae_le _ (hae.mono fun s hs => ENNReal.le_sub_of_add_le_right (ne_top_of_lt (le_add_self.trans_lt hs)) hs.le)
    have h2 : M.best B j d ≤ 1 := essSup_le_of_ae_le _ (ae_of_all _ (given_le_one j d ht hB))
    obtain ⟨s, hs⟩ := hae.exists
    exact (ENNReal.sub_lt_self (ne_top_of_le_ne_top ENNReal.one_ne_top h2) (ne_zero_of_lt hs) hδ).not_ge h1
  refine ⟨_, hy, ?_⟩
  have e : δ = ∑' d, M.data d * δ := by rw [ENNReal.tsum_mul_right, M.data.tsum_coe, one_mul]
  rw [pass, mean, mean]
  conv_rhs => rw [e, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun d => ?_
  rw [← mul_add, ← e, pass_update j d ht hB hy]
  refine mul_le_mul_right ?_ _
  have : IsProbabilityMeasure (M.stateDist j)[|{s | M.best B j d ≤ M.given B j d s + δ}] :=
    cond_isProbabilityMeasure (hy d).2
  calc M.best B j d = ∫⁻ _, M.best B j d ∂(M.stateDist j)[|{s | M.best B j d ≤ M.given B j d s + δ}] := by simp
    _ ≤ ∫⁻ s, M.given B j d s + δ ∂(M.stateDist j)[|{s | M.best B j d ≤ M.given B j d s + δ}] :=
        lintegral_mono_ae (ae_cond_mem (hy d).1)
    _ = _ := by rw [lintegral_add_right _ measurable_const]; simp

theorem measurable_passDensity (ht : M.TestOk) :
    Measurable fun p : ((Fin T → State R n) × Vec R n) × Vec R n => M.passDensity j d p.1.1 p.1.2 p.2 := by
  have h0 : Measurable fun p : ((Fin T → State R n) × Vec R n) × Vec R n => (p.2, p.1.2) :=
    measurable_snd.prodMk measurable_fst.snd
  have hb : Measurable fun p : ((Fin T → State R n) × Vec R n) × Vec R n => (p.1.2, p.2 - M.mul d p.1.2) :=
    (M.measurable_back d).comp h0
  have h1 : Measurable fun p : ((Fin T → State R n) × Vec R n) × Vec R n =>
      update p.1.1 j (p.1.2, p.2 - M.mul d p.1.2) := measurable_update'.comp (measurable_fst.fst.prodMk hb)
  exact ((M.measurable_pieceDensity j).comp hb.snd).mul ((ht d).1.comp h1)

theorem mean_passDensity (z u : Vec R n) : ∫⁻ x, ENNReal.ofReal (M.passDensity j d x u z) ∂M.playDist B d =
    ENNReal.ofReal (M.pieceDensity j (z - M.mul d u)) * M.given B j d (u, z - M.mul d u) := by
  simp only [passDensity, ENNReal.ofReal_mul (M.pieceDensity_nonneg j _)]
  exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

theorem pass_eq (ht : M.TestOk) (h : M.PiecesOk) (hB : ∀ i, M.Allowed i (B i)) (hj : B j = honest) :
    ∫⁻ x, ENNReal.ofReal (M.acc d x) ∂M.playDist B d =
      ∫⁻ z, ∫⁻ u, ∫⁻ x, ENNReal.ofReal (M.passDensity j d x u z) ∂M.playDist B d ∂M.keyDist j := by
  have e := pass_update j d ht hB (M.allowed_honest j)
  rw [← hj, update_eq_self, hj] at e
  simp_rw [mean_passDensity]
  rw [e, ← M.lintegral_stateDist j d h (measurable_given j d ht hB)]; simp [honest]

theorem mean_passDensity_le (ht : M.TestOk) (h : M.PiecesOk) (hB : ∀ i, M.Allowed i (B i)) :
    ∀ᵐ z, ∀ᵐ u ∂M.keyDist j, ∫⁻ x, ENNReal.ofReal (M.passDensity j d x u z) ∂M.playDist B d ≤
      M.best B j d * ENNReal.ofReal (M.pieceDensity j (z - M.mul d u)) := by
  have hb := M.measurable_back d
  have hsub : Measurable fun s => M.given B j d s - M.best B j d := (measurable_given j d ht hB).sub_const _
  have h0 : ∫⁻ s, M.given B j d s - M.best B j d ∂M.stateDist j = 0 :=
    (lintegral_eq_zero_iff hsub).2 ((ENNReal.ae_le_essSup _).mono fun s hs => tsub_eq_zero_of_le hs)
  have hm : Measurable fun p : Vec R n × Vec R n => ENNReal.ofReal (M.pieceDensity j (p.1 - M.mul d p.2)) *
      (M.given B j d (p.2, p.1 - M.mul d p.2) - M.best B j d) :=
    ((M.measurable_pieceDensity j).comp hb.snd).ennreal_ofReal.mul (hsub.comp hb)
  rw [M.lintegral_stateDist j d h hsub] at h0
  refine ((lintegral_eq_zero_iff hm.lintegral_prod_right').1 h0).mono fun z hz => ?_
  refine ((lintegral_eq_zero_iff (hm.comp measurable_prodMk_left)).1 hz).mono fun u hu => ?_
  rw [mean_passDensity, mul_comm (M.best B j d)]
  rcases mul_eq_zero.1 hu with h1 | h1
  · simp only at h1; rw [h1]; simp
  · exact mul_le_mul_right (tsub_eq_zero_iff_le.1 h1) _

theorem measurable_passDensity_left (ht : M.TestOk) (u z : Vec R n) : Measurable fun x => M.passDensity j d x u z :=
  measurable_const.mul ((ht d).1.comp measurable_update_left)

theorem measurable_error (ht : M.TestOk) {G : (Fin T → State R n) × Vec R n → ℝ} (hG : Measurable G) :
    Measurable fun p : ((Fin T → State R n) × Vec R n) × Vec R n =>
      ENNReal.ofReal (hell (M.passDensity j d p.1.1 p.1.2 p.2) (G (p.1.1, p.2))) := by
  have h1 : Measurable fun p : ((Fin T → State R n) × Vec R n) × Vec R n => (p.1.1, p.2) :=
    measurable_fst.fst.prodMk measurable_snd
  exact measurable_hell (measurable_passDensity j d ht) (hG.comp h1)

theorem measurable_section {X U Z : Type*} [MeasurableSpace X] [MeasurableSpace U] [MeasurableSpace Z]
    (μ : Measure X) [SFinite μ] {h : X → U → Z → ℝ≥0∞} (hh : Measurable fun p : (X × U) × Z => h p.1.1 p.1.2 p.2)
    (z : Z) : Measurable fun u => ∫⁻ x, h x u z ∂μ :=
  Measurable.lintegral_prod_left' (f := fun p => h p.1 p.2 z) (hh.comp measurable_prodMk_right)

/-- The bound for one party inside a play, at fixed data. -/
theorem step_at (ht : M.TestOk) (h : M.PiecesOk) {τ K κ η : ℝ} {w : Fin R → ℝ} (hτ : 0 < τ) (hc : M.ChallengesOk τ)
    (hw : Weights n τ w) (hs : ∀ r, 0 < w r → M.spread j r ≠ 0) (hK : 0 < K) (hκ : 0 < κ) (hκ2 : κ ≤ 2) (hη : 0 < η)
    (hB : ∀ i, M.Allowed i (B i)) (hj : B j = honest) {G : (Fin T → State R n) × Vec R n → ℝ} (hG : Measurable G) :
    ∫⁻ x, ENNReal.ofReal (M.acc d x) ∂M.playDist B d ≤
      ENNReal.ofReal ((1 + η) * M.kept j τ K κ w) * M.best B j d +
      ENNReal.ofReal ((1 + 1 / η) * (1 + √(rarity K)) ^ 2) *
        ∫⁻ x, ∫⁻ u, ∫⁻ z, ENNReal.ofReal (hell (M.passDensity j d x u z) (G (x, z)))
          ∂volume ∂M.keyDist j ∂M.playDist B d := by
  have := prob_play d hB
  have hPx := measurable_passDensity_left (M := M) j d ht
  have hGx : ∀ z, Measurable fun x => G (x, z) := fun z => hG.comp measurable_prodMk_right
  have hE := measurable_error (M := M) j d ht hG
  have hF := measurable_section (M.playDist B d) (h := fun x u z => ENNReal.ofReal (M.passDensity j d x u z))
    (measurable_passDensity j d ht).ennreal_ofReal
  have he := measurable_section (M.playDist B d)
    (h := fun x u z => ENNReal.ofReal (hell (M.passDensity j d x u z) (G (x, z)))) hE
  rw [pass_eq j d ht h hB hj, swap_three (M.playDist B d) (M.keyDist j) volume
    (h := fun x u z => ENNReal.ofReal (hell (M.passDensity j d x u z) (G (x, z)))) hE]
  refine M.one_party j d h hτ hc hw hs hK hκ hκ2 hη hF he
    (fun z => ∫⁻ x, ENNReal.ofReal (G (x, z)) ∂M.playDist B d) _ (fun z u => sqrt_mix _ (hPx u z) (hGx z))
    (fun z u => ?_) (mean_passDensity_le j d ht h hB)
  simp_rw [hell_comm _ (G _)]
  exact sqrt_mix (M.playDist B d) (hGx z) (hPx u z)

/-- The bound for one party inside a play. -/
theorem step (ht : M.TestOk) (h : M.PiecesOk) {τ K κ η : ℝ} {w : Fin R → ℝ} (hτ : 0 < τ) (hc : M.ChallengesOk τ)
    (hw : Weights n τ w) (hs : ∀ r, 0 < w r → M.spread j r ≠ 0) (hK : 0 < K) (hκ : 0 < κ) (hκ2 : κ ≤ 2) (hη : 0 < η)
    (hB : ∀ i, M.Allowed i (B i)) (hj : B j = honest) {G : D → (Fin T → State R n) × Vec R n → ℝ}
    (hG : ∀ d, Measurable (G d)) :
    M.pass B ≤ ENNReal.ofReal ((1 + η) * M.kept j τ K κ w) * mean M.data (M.best B j) +
      ENNReal.ofReal ((1 + 1 / η) * (1 + √(rarity K)) ^ 2) * M.simError j B G := by
  rw [pass, simError, mean, mean, mean, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun d => ?_
  rw [mul_left_comm _ (M.data d), mul_left_comm _ (M.data d), ← mul_add]
  exact mul_le_mul_right (step_at j d ht h hτ hc hw hs hK hκ hκ2 hη hB hj (hG d)) _

end Model
end LowerBounds.Reject.Gauss
