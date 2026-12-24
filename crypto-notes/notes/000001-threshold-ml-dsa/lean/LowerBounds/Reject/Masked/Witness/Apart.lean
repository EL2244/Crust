import LowerBounds.Reject.Masked.Witness.Cut
/-! # Independent parts

Each signer has one hidden vector as its part. The cut test is then the joint cut of the model for checked inputs. -/
noncomputable section
namespace LowerBounds.Reject.Masked.Witness
open MeasureTheory ProbabilityTheory Real Finset Function
open LowerBounds.Reject.Gauss (Vec hell)
open scoped ENNReal NNReal InnerProductSpace

variable {T R n : ℕ} {D : Type} [MeasurableSpace D] {S : Model T R n T D} {τ : ℝ}

/-- The unit vectors. -/
def own (T : ℕ) (h : Fin T) : Fin T → ℝ := Pi.single h 1

theorem sum_own : ∑ h, own T h = fun _ => 1 := univ_sum_single _

theorem coe_tilt (d : D) (x : Fin T → Gauss.State R n) :
    (tilt S (own T) d (fun j => (x j).1) (fun j => (x j).2) : ℝ) = ∏ j, (gauss S).ratio j (S.chal d) (x j) := by
  have e : ∀ j, comb (fun j => (x j).1) (own T j) = (x j).1 := fun j => by simp [comb, own, Pi.single_apply, ite_smul]
  simp only [tilt, one, NNReal.coe_prod, e, Real.coe_toNNReal _ ((gauss S).ratio_nonneg _ _ _)]

theorem lintegral_states {F : (Fin T → Vec R n) × (Fin T → Vec R n) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ E, ∫⁻ y, F (E, y) ∂S.pieces ∂S.hidden =
      ∫⁻ x, F (fun j => (x j).1, fun j => (x j).2) ∂Measure.pi (gauss S).stateDist := by
  rw [← lintegral_prod _ hF.aemeasurable, pieces_eq]
  exact ((measurePreserving_arrowProdEquivProdArrow _ _ _ (gauss S).keyDist (gauss S).pieceDist).lintegral_comp hF).symm

/-- The cut on independent parts, from a bound on the moments of the ratios. -/
theorem apart_cut (hS : S.Ok τ) (hk : S.key = fun _ => 1) {g : ℝ≥0} {μ ε : ℝ} {s : ℕ} (hs : 0 < s) (hε : 0 ≤ ε) (hμ0 : 0 ≤ μ)
    (hμ : ∀ j d, ∫⁻ x, ENNReal.ofReal ((gauss S).ratio j (S.chal d) x ^ (s + 1)) ∂(gauss S).stateDist j ≤ ENNReal.ofReal μ)
    (he : g ^ (s + 1) * μ ^ T / (exp 1 * s) ^ 2 ≤ ε * (g - g ^ (s + 1) * μ ^ T)) :
    ENNReal.ofReal (g - g ^ (s + 1) * μ ^ T) ≤ (cutTest S (own T) g).pass ∧
      ∀ (ι : Type) (miss : ι → Finset (Fin T)) (lack : ι → Fin T → ℝ), (∀ J, (miss J).Nonempty) →
        (∀ J h, h ∉ miss J → lack J h = 0) → KeyFree (cutTest S (own T) g) miss lack ε := by
  have := hS.1
  have hr := (gauss S).measurable_ratio
  have r0 := (gauss S).ratio_nonneg
  have cut := fun d => Gauss.cut_bounds (Measure.pi (gauss S).stateDist)
    (f := fun x => ∏ j, (gauss S).ratio j (S.chal d) (x j))
    (Finset.measurable_prod _ fun j _ => (hr j _).comp (measurable_pi_apply j)) (fun x => prod_nonneg fun j _ => r0 j _ _)
    (μ := μ ^ T) g.coe_nonneg hs (by positivity) (by
      simp_rw [ENNReal.ofReal_prod_of_nonneg fun j _ => r0 j _ _]
      rw [Gauss.lintegral_pi_prod (gauss S).stateDist fun j => (hr j _).ennreal_ofReal]
      simp [(gauss S).ratio_mean _ _ (piecesOk hS)]) (by
      simp_rw [← prod_pow, ENNReal.ofReal_prod_of_nonneg fun j _ => pow_nonneg (r0 j _ _) _]
      rw [Gauss.lintegral_pi_prod (gauss S).stateDist fun j => ((hr j _).pow_const _).ennreal_ofReal, ENNReal.ofReal_pow hμ0]
      simpa using prod_le_prod' (s := univ) fun j _ => hμ j d)
  have ht : ∀ d, Measurable fun p : (Fin T → Vec R n) × (Fin T → Vec R n) => g * tilt S (own T) d p.1 p.2 := fun d => by
    simpa only [comp_def] using ((measurable_tilt hS (own T)).comp (measurable_prodMk_left (x := d))).const_mul g
  have hc := fun d => (measurable_const (a := (1 : ℝ≥0))).min (ht d)
  have hp : ENNReal.ofReal (g - g ^ (s + 1) * μ ^ T) ≤ (cutTest S (own T) g).pass := by
    refine le_trans (by simp [cutTest]) (lintegral_mono (f := fun _ => ENNReal.ofReal (g - g ^ (s + 1) * μ ^ T)) fun d => ?_)
    refine (cut d).1.trans_eq (Eq.trans (lintegral_congr fun x => ?_) (lintegral_states (hc d).coe_nnreal_ennreal).symm)
    rw [← coe_tilt, ← ENNReal.ofReal_coe_nnreal]; simp
  refine ⟨hp, fun ι miss lack hm ho J => ?_⟩
  obtain ⟨G, hG, h⟩ := near (cutTest_ok hS (own T) g) (hm J) (ψ := lack J) (sum_own.trans hk.symm)
    (fun h hh => by simp [own, ho J h hh]) g
  refine ⟨G, hG, h.trans (le_trans (lintegral_mono (g := fun _ => ENNReal.ofReal (ε * (g - g ^ (s + 1) * μ ^ T))) fun d => ?_) ?_)⟩
  · refine (lintegral_states (Gauss.measurable_hell (hc d).coe_nnreal_real (ht d).coe_nnreal_real)).trans_le
      (le_trans (le_of_eq (lintegral_congr fun x => ?_)) ((cut d).2.trans (ENNReal.ofReal_le_ofReal he)))
    rw [← coe_tilt]; simp
  · rw [ENNReal.ofReal_mul hε]
    exact le_trans (by simp [cutTest]) (mul_le_mul_right hp _)

/-- One level, with the unit vectors and no pads. -/
def level (T : ℕ) : Chain T T 0 (Fin T) where
  miss h := {h}
  lack := own T
  block _ h := h
  level _ := 0
  first := id
  pad _ := 0

theorem inner_level (h h' : Fin T) : ⟪(level T).padded h, (level T).padded h'⟫_ℝ = if h = h' then 1 else 0 := by
  simp [Chain.padded, level, own, PiLp.inner_apply, Pi.single_apply, eq_comm]

theorem norm_level (c : Fin T → ℝ) : ‖∑ h, c h • (level T).padded h‖ ^ 2 = ∑ h, c h ^ 2 := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, inner_level]
  simp [sq]

theorem norm_one (h : Fin T) : ‖(level T).padded h‖ ^ 2 = 1 := by
  rw [← real_inner_self_eq_norm_sq, inner_level, if_pos rfl]

theorem mem_level (h : Fin T) : (level T).padded h ∈ (level T).span 1 :=
  Submodule.subset_span ⟨h, by simp [level], rfl⟩

theorem level_ok : (level T).Ok fun _ => 1 :=
  ⟨fun J => by simp [level, own], Fin.val_injective, fun _ _ _ _ _ h => h, fun _ => rfl, fun J => by simp [level]⟩

theorem level_shift : (level T).Shift (level T).padded := by
  refine ⟨fun _ => (level T).padded, fun h => by simp, fun r h => ?_⟩
  obtain rfl : r = 0 := Subsingleton.elim (α := Fin 1) _ _
  refine ⟨mem_level h, fun J _ i hi => ?_⟩
  obtain rfl : i = J := mem_singleton.1 hi
  rw [inner_level]
  simp [Chain.avg, level, Fin.val_inj, filter_eq']

theorem level_gap : (level T).Gap 1 := fun c => by
  simp only [show ∀ h, (level T).first h = h from fun _ => rfl, norm_level, norm_one, mul_one, one_mul, le_refl]

theorem level_peak (hT : 0 < T) : (level T).Peak (level T).padded (1 / T) := fun c => by
  have hb : (level T).span ((0 : Fin 1) : ℕ) = ⊥ := by simp [Chain.span]
  have hf : ∀ h, ((level T).fresh 0).starProjection ((level T).padded h) = (level T).padded h := fun h =>
    Submodule.starProjection_eq_self_iff.2 ⟨mem_level h, by rw [hb]; simp⟩
  have : (T : ℝ) ≠ 0 := by positivity
  simp [hf, norm_level, norm_one, this]

theorem level_value (hT : 0 < T) : value (level T).padded = 1 := by
  have : (T : ℝ) ≠ 0 := by positivity
  simp [value, norm_one, this]

end LowerBounds.Reject.Masked.Witness
