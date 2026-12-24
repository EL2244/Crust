import LowerBounds.Reject.AnyLaw.Shares.Proof.BoundTilt
/-! # The bound for plain tests on dependent shares -/
noncomputable section
namespace LowerBounds.Reject.AnyLaw.Shares
open MeasureTheory ProbabilityTheory Function Finset Real
open LowerBounds.Reject.Gauss (Vec hell)
open LowerBounds.Reject.AnyLaw.Covariance (mul keyDist)
open LowerBounds.Reject.AnyLaw.Shares.Mix (again)
open scoped ENNReal NNReal InnerProductSpace

namespace Bound
variable {T R n M : ℕ} {D Ω Msg : Type} [MeasurableSpace D] [MeasurableSpace Ω] {P : Protocol T R n M D Ω Msg} [Countable Msg]

theorem measurable_errorAt (h : P.Ok) (j : Fin T) {S : List Msg → D × Material R n M × (Fin T → Vec R n × Ω) × Vec R n → ℝ≥0}
    (hS : ∀ tr, Measurable (S tr)) : Measurable (errorAt P j S) :=
  measurable_mean h (g := fun q => ∫⁻ E, ∑' tr, ∫⁻ z, term P j (S tr) tr ((q, E), z) ∂volume ∂material R n M)
    (Measurable.tsum fun tr => (measurable_term h j (hS tr) tr).lintegral_prod_right').lintegral_prod_right'

theorem errorAt_eq (h : P.Ok) (j : Fin T) {S : List Msg → D × Material R n M × (Fin T → Vec R n × Ω) × Vec R n → ℝ≥0}
    (hS : ∀ tr, Measurable (S tr)) (d : D) :
    errorAt P j S d = ∑' tr, ∫⁻ x, ∫⁻ z, ∫⁻ E, term P j (S tr) tr (((d, x), E), z) ∂material R n M ∂volume ∂P.play d := by
  have hm := fun tr => measurable_term h j (hS tr) tr
  have h1 : ∀ tr, Measurable fun q => ∫⁻ z, term P j (S tr) tr (q, z) ∂volume := fun tr => (hm tr).lintegral_prod_right'
  have e : ∀ tr x, ∫⁻ z, ∫⁻ E, term P j (S tr) tr (((d, x), E), z) ∂material R n M ∂volume =
      ∫⁻ E, ∫⁻ z, term P j (S tr) tr (((d, x), E), z) ∂volume ∂material R n M := fun tr x =>
    lintegral_lintegral_swap ((hm tr).comp ((measurable_const.prodMk measurable_snd).prodMk measurable_fst)).aemeasurable
  simp_rw [e]
  rw [← lintegral_tsum fun tr => by
    exact ((h1 tr).lintegral_prod_right'.comp (measurable_prodMk_left (x := d))).aemeasurable]
  exact lintegral_congr fun x => lintegral_tsum fun tr => ((h1 tr).comp measurable_prodMk_left).aemeasurable

/-- The bound at fixed data. -/
theorem pass_at (h : P.Ok) {δ x η lam : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hx : 0 < T → 0 < x ∧ x < 1) (hx0 : 0 ≤ x) (hη : 0 < η)
    (hη1 : η < 1) (h0 : 0 < lam) (hgap : P.Gap lam)
    {S : Fin T → List Msg → D × Material R n M × (Fin T → Vec R n × Ω) × Vec R n → ℝ≥0} (hS : ∀ j tr, Measurable (S j tr))
    (d : D) : ∫⁻ E, ∫⁻ y in {y | ∃ tr, P.Passes d E y tr}, P.keep d (fun i => (y i).1 + P.shift i d E) ∂P.play d ∂material R n M ≤
      ENNReal.ofReal (((1 + η) / (1 - η)) ^ (2 * T) / (1 - x) ^ T) *
        ∫⁻ z, ∫⁻ E, (∏ j, P.blurred δ j d E (z j)) * P.cap d (∑ j, z j) ∂material R n M ∂Measure.pi (fun _ => volume) +
      ∑ j, ENNReal.ofReal ((1 + T * (T + 1) / η ^ 2) / 2 / lam + T * ((1 + 1 / √δ) ^ 2 / x) / (1 - η) ^ 2 / 2) *
        (2 * errorAt P j (S j) d) := by
  have hk : Measurable (P.keep d) := h.1.1.2.2.2.2.2.1.comp measurable_prodMk_left
  choose w q hw hw' using fun i => (reached (Vec R n) (Vec R n) (keyDist n fun r => P.reach i * P.spread r)
    (fun z u => P.piece i d (z - mul (P.chal d) u)) δ ((h.1.1.2.2.2.1 i).1.comp (measurable_const.prodMk (measurable_fst.sub
      ((measurable_mul h).comp (measurable_const.prodMk measurable_snd))))) hδ hδ1).1
  choose a A hA hE using Plain.exists_sides h.1 d
  have mb := fun tr => measurable_tilted h d hw (hA tr)
  have cover : ∀ E, ∫⁻ y in {y | ∃ tr, P.Passes d E y tr}, P.keep d (fun i => (y i).1 + P.shift i d E) ∂P.play d ≤
      ∑' tr : {tr // a tr}, ∫⁻ z, (P.keep d z * ∏ i, own P d (A tr) z i E : ℝ≥0) ∂Measure.pi fun _ => volume := fun E => by
    have : {y | ∃ tr, P.Passes d E y tr} = ⋃ tr : {tr // a tr}, {y | ∀ i, ((share P i E, (y i).1), (y i).2) ∈ A tr i} := by
      ext y; simp only [Protocol.Passes, hE, Set.mem_ofPred_eq, Set.mem_iUnion, Subtype.exists, exists_prop]; rfl
    rw [this]
    exact (lintegral_iUnion_le _ _).trans_eq (tsum_congr fun tr => joint_eq h d (hA _) _)
  refine (lintegral_mono cover).trans ?_
  rw [lintegral_tsum fun tr => by
    exact (measurable_joint h d (hA _)).coe_nnreal_ennreal.lintegral_prod_left'.aemeasurable]
  refine (ENNReal.tsum_le_tsum fun tr : {tr // a tr} => one_transcript h hδ hx hx0 hη hη1 h0 hgap d hw
    (fun j z => (hw' j z).1) (tr := tr) (hA tr) (fun y => by simp [hE, tr.2]) fun j => hS j tr).trans ?_
  rw [ENNReal.tsum_add, Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
  refine add_le_add ?_ (sum_le_sum fun j _ => ?_)
  · rw [← lintegral_tsum fun tr => by
        exact ((hk.coe_nnreal_ennreal.const_mul _).mul (mb _).lintegral_prod_right').aemeasurable,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun z => ?_
    rw [ENNReal.tsum_mul_left, ← lintegral_tsum fun tr => by exact ((mb _).comp measurable_prodMk_left).aemeasurable,
      lintegral_mul_const' _ _ ENNReal.coe_ne_top, mul_assoc, mul_comm (P.keep d z : ℝ≥0∞)]
    exact mul_le_mul_right (mul_le_mul' (lintegral_mono (all_le h d hw (fun j z => (hw' j z).2.1) a hA
      (fun p p' y h h' => ((hE p y).2 h).unique ((hE p' y).2 h')) z)) (ENNReal.coe_le_coe.2 (h.1.1.2.2.2.2.2.2.2.1 d z))) _
  · rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, errorAt_eq h j (hS j)]
    exact le_of_eq_of_le (by rfl) (mul_le_mul_right (mul_le_mul_right (ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective _) _) _)

omit [Countable Msg] in
/-- The mean over the material may come first. -/
theorem order (h : P.Ok) {g : D → (Fin T → Vec R n) → Material R n M → ℝ≥0∞}
    (hg : Measurable fun p : (D × (Fin T → Vec R n)) × Material R n M => g p.1.1 p.1.2 p.2) :
    ∫⁻ d, ∫⁻ z, ∫⁻ E, g d z E * P.cap d (∑ j, z j) ∂material R n M ∂Measure.pi (fun _ => volume) ∂P.data =
      ∫⁻ E, P.talk.kept (fun d z => g d z E) ∂material R n M := by
  have : IsProbabilityMeasure P.data := h.1.1.2.1
  have hc : Measurable (uncurry P.cap) := h.1.1.2.2.2.2.2.2.1
  have hs : Measurable fun z : Fin T → Vec R n => ∑ j, z j := Finset.measurable_sum _ fun j _ => measurable_pi_apply j
  have mC : Measurable fun p : D × (Fin T → Vec R n) => (P.cap p.1 (∑ j, p.2 j) : ℝ≥0∞) :=
    (hc.comp (measurable_fst.prodMk (hs.comp measurable_snd))).coe_nnreal_ennreal
  have mK := Measurable.fun_mul hg (Measurable.fun_comp mC measurable_fst)
  refine (lintegral_prod _ mK.lintegral_prod_right'.aemeasurable).symm.trans
    ((lintegral_lintegral_swap (f := fun (p : D × (Fin T → Vec R n)) E => g p.1 p.2 E * P.cap p.1 (∑ j, p.2 j))
      mK.aemeasurable).trans ?_)
  exact lintegral_congr fun E => lintegral_prod _ (mK.comp measurable_prodMk_right).aemeasurable

end Bound

/-- The bound for plain tests on dependent shares. -/
theorem lowerBound_holds : LowerBound := by
  intro T R n M D Ω Msg _ _ _ P ε δ η lam h hε hk hδ hδ1 hη hη1 h0 hgap
  set x := gain (T * ε) δ with hxd
  have h1 : 0 < 1 - η := sub_pos.2 hη1
  have hx0 : 0 ≤ x := mul_nonneg (sqrt_nonneg _) (by positivity)
  rcases le_or_gt (1 - (1 + T * (T + 1) / η ^ 2) * (T * ε / lam) - T * x / (1 - η) ^ 2) 0 with hc | hc
  · rw [ENNReal.ofReal_of_nonpos hc, zero_mul]; exact zero_le
  have hx : 0 < T → 0 < x ∧ x < 1 := fun hT => by
    have hT' : (1 : ℝ) ≤ T := by exact_mod_cast hT
    refine ⟨mul_pos (sqrt_pos.2 (by positivity)) (by positivity), ?_⟩
    have h2 : T * x / (1 - η) ^ 2 < 1 := by
      have : 0 ≤ (1 + T * (T + 1) / η ^ 2) * (T * ε / lam) := by positivity
      linarith
    rw [div_lt_one (by positivity)] at h2
    nlinarith
  choose S hS herr using hk
  have : IsProbabilityMeasure P.data := h.1.1.2.1
  have hp1 : P.pass ≤ 1 := by
    refine (lintegral_mono (g := fun _ => 1) fun d => (lintegral_mono (g := fun _ => 1) fun E => ?_).trans (by simp)).trans
      (by simp)
    have := Bound.prob_play h d
    refine (setLIntegral_le_lintegral _ _).trans ((lintegral_mono (g := fun _ => 1) fun y => ?_).trans (by simp))
    exact ENNReal.coe_le_one_iff.2 ((h.1.1.2.2.2.2.2.2.2.1 _ _).trans (h.1.1.2.2.2.2.2.2.2.2 _ _))
  set c := (1 + T * (T + 1) / η ^ 2) / 2 / lam + T * ((1 + 1 / √δ) ^ 2 / x) / (1 - η) ^ 2 / 2 with hcd
  have hm := fun j => ((Bound.measurable_errorAt h j (hS j)).const_mul 2).const_mul (ENNReal.ofReal c)
  have e : T * (c * (2 * ε)) = (1 + T * (T + 1) / η ^ 2) * (T * ε / lam) + T * x / (1 - η) ^ 2 := by
    rcases Nat.eq_zero_or_pos T with rfl | hT
    · simp
    have h2 : (1 + 1 / √δ) ^ 2 * (T * ε) = x ^ 2 := by rw [hxd, gain, mul_pow, sq_sqrt (by positivity)]; ring
    have h3 : (1 + 1 / √δ) ^ 2 / x * (T * ε) = x := by rw [div_mul_eq_mul_div, h2, sq, mul_div_cancel_right₀ _ (hx hT).1.ne']
    rw [hcd]
    linear_combination (T / (1 - η) ^ 2) * h3
  have order := Bound.order h (g := fun d z E => ∏ j, P.blurred δ j d E (z j)) (Finset.measurable_prod _ fun j _ =>
    Measurable.fun_comp (f := fun p : (D × (Fin T → Vec R n)) × Material R n M => ((p.1.1, p.1.2 j), p.2))
      (Bound.measurable_blurred h hδ hδ1 j) (by fun_prop))
  have main := lintegral_mono (μ := P.data) (Bound.pass_at h hδ hδ1 hx hx0 hη hη1 h0 hgap hS)
  rw [lintegral_add_right _ (Finset.measurable_sum _ fun j _ => hm j), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, order,
    lintegral_finsetSum _ fun j _ => hm j] at main
  rw [sub_sub, ← e, ENNReal.ofReal_sub _ (by positivity), ENNReal.ofReal_one,
    ENNReal.sub_mul fun _ _ => ne_top_of_le_ne_top ENNReal.one_ne_top hp1, one_mul, tsub_le_iff_right]
  refine main.trans (add_le_add_right ((sum_le_sum (g := fun _ => ENNReal.ofReal (c * (2 * ε)) * P.pass)
    fun j _ => ?_).trans_eq ?_) _)
  · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul' _ _ ENNReal.ofNat_ne_top,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, mul_assoc, mul_assoc]
    exact mul_le_mul_right (mul_le_mul_right (herr j) _) _
  · rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg T),
      ENNReal.ofReal_natCast, mul_assoc]

end LowerBounds.Reject.AnyLaw.Shares
