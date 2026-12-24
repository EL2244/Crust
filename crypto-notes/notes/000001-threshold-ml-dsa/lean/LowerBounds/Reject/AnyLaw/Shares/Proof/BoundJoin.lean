import LowerBounds.Reject.AnyLaw.Shares.Proof.BoundPair
import LowerBounds.Reject.AnyLaw.Main
/-! # A nearly constant product obeys the bound for each factor -/
noncomputable section
namespace LowerBounds.Reject.AnyLaw.Shares.Join
open MeasureTheory ProbabilityTheory Finset Real Function
open LowerBounds.Reject.Gauss (hell)
open scoped ENNReal NNReal

/-- The step at one point where the product and all its means lie near `m`. -/
theorem point {t : ℕ} {m η x : ℝ} (hm : 0 < m) (hη : 0 < η) (hη1 : η < 1) (hx : x < 1) (a : ℝ≥0) (n : Fin (t + 1) → ℝ≥0)
    (h0 : a * ∏ i, n i ≠ 0) (hF : ((a * ∏ i, n i : ℝ≥0) : ℝ) ≤ ((1 + η) * m) ^ 2) {A : Fin (t + 1) → ℝ≥0∞} {y : ℝ≥0∞}
    (h : ∀ j, ENNReal.ofReal (((1 - η) * m) ^ 2) ≤ ENNReal.ofReal (1 / (1 - x)) * ((a * ∏ i ∈ univ.erase j, n i : ℝ≥0) * A j) +
      ENNReal.ofReal (((1 - η) * m) ^ 2) * y) :
    ENNReal.ofReal (m ^ 2) * (1 - y) ^ (t + 1) ≤
      ENNReal.ofReal (((1 + η) / (1 - η)) ^ (2 * (t + 1)) / (1 - x) ^ (t + 1)) * a * ∏ j, A j := by
  have h1 : 0 < 1 - η := sub_pos.2 hη1
  have h2 : 0 < 1 - x := sub_pos.2 hx
  have hN : ∏ j, (a * ∏ i ∈ univ.erase j, n i) = a * (a * ∏ i, n i) ^ t := by
    refine mul_right_cancel₀ h0 ?_
    have e : ∀ j, (a * ∏ i ∈ univ.erase j, n i) * n j = a * ∏ i, n i := fun j => by
      rw [mul_assoc, prod_erase_mul _ _ (mem_univ j)]
    rw [mul_left_comm, ← prod_mul_distrib, prod_congr rfl fun j _ => e j]
    simp [pow_succ, mul_assoc]
  have h3 : ∀ j, ENNReal.ofReal (((1 - η) * m) ^ 2) * (1 - y) ≤
      ENNReal.ofReal (1 / (1 - x)) * ((a * ∏ i ∈ univ.erase j, n i : ℝ≥0) * A j) := fun j => by
    rw [ENNReal.mul_sub fun _ _ => ENNReal.ofReal_ne_top, mul_one]
    exact tsub_le_iff_right.2 (h j)
  have h4 := prod_le_prod' (s := univ) fun j _ => h3 j
  rw [prod_const, prod_mul_distrib, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, mul_pow,
    ← ENNReal.ofNNReal_finsetProd, hN, ENNReal.coe_mul, ENNReal.coe_pow] at h4
  have h5 : ((a * ∏ i, n i : ℝ≥0) : ℝ≥0∞) ≤ ENNReal.ofReal (((1 + η) * m) ^ 2) := by
    rw [← ENNReal.ofReal_coe_nnreal]; exact ENNReal.ofReal_le_ofReal hF
  have h6 := mul_le_mul_right (h4.trans (mul_le_mul_right (mul_le_mul_left (mul_le_mul_right (pow_le_pow_left' h5 t) _) _) _))
    (ENNReal.ofReal (m ^ 2 / (((1 - η) * m) ^ 2) ^ (t + 1)))
  rw [← mul_assoc, ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity),
    div_mul_cancel₀ _ (by positivity), ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_pow (by positivity)] at h6
  refine h6.trans ?_
  rw [mul_comm (a : ℝ≥0∞), ← mul_assoc, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  refine mul_le_mul_left (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _) _
  have e : m ^ 2 / (((1 - η) * m) ^ 2) ^ (t + 1) * (1 / (1 - x)) ^ (t + 1) * (((1 + η) * m) ^ 2) ^ t =
      ((1 + η) / (1 - η)) ^ (2 * (t + 1)) / (1 - x) ^ (t + 1) / (1 + η) ^ 2 := by
    simp only [div_pow, mul_pow, pow_mul, pow_succ, one_pow]; field_simp
  rw [e]
  exact div_le_self (by positivity) (one_le_pow₀ (by linarith))

variable {X : Type} [MeasurableSpace X] (ν : Measure X) [IsProbabilityMeasure ν]

/-- The mean against the weighted mean, about the mean of the root. -/
theorem one {δ x : ℝ} (hδ : 0 < δ) (hx : 0 < x) (hx1 : x < 1) {n w : X → ℝ≥0} (hn : Measurable n) (hw : Weight ν δ w) (c : ℝ≥0)
    (hL : MemLp (fun y => √((c * n y : ℝ≥0) : ℝ)) 2 ν) :
    ENNReal.ofReal ((∫ y, √((c * n y : ℝ≥0) : ℝ) ∂ν) ^ 2) ≤ ENNReal.ofReal (1 / (1 - x)) * (c * ∫⁻ y, w y * n y ∂ν) +
      ENNReal.ofReal ((1 + 1 / √δ) ^ 2 / x) * ENNReal.ofReal (Var[fun y => √((c * n y : ℝ≥0) : ℝ); ν]) := by
  set g := ∫ y, √((c * n y : ℝ≥0) : ℝ) ∂ν
  have hg : 0 ≤ g := integral_nonneg fun _ => sqrt_nonneg _
  have h1 := weightedMean X ν (fun y => c * n y) w (g ^ 2).toNNReal δ x (hn.const_mul c) hδ hw hx hx1
  have h2 := split ν hL 0
  have h3 := split ν hL g
  simp only [sub_zero, sq_sqrt (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal] at h2
  simp only [hell, Real.coe_toNNReal _ (sq_nonneg g), sqrt_sq hg] at h1
  rw [h3, h2, sub_self, sq (0 : ℝ), mul_zero, ENNReal.ofReal_zero, add_zero] at h1
  simp_rw [ENNReal.coe_mul, mul_left_comm _ (c : ℝ≥0∞)] at h1
  rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top] at h1
  exact le_add_self.trans h1

/-- Let each map `r j` draw a part of the point again, on which only the factor `n j` depends. The mean of the product is then
at most a constant times the product of the weighted means, plus losses in what new draws move the root. -/
theorem join {T : ℕ} {r : Fin T → X → X → X} (hr : ∀ j, MeasurePreserving (fun p : X × X => r j p.1 p.2) (ν.prod ν) ν)
    (hrr : ∀ j u y y', r j (r j u y) y' = r j u y') {n : Fin T → X → ℝ≥0} (hn : ∀ i, Measurable (n i))
    (hi : ∀ j i, i ≠ j → ∀ u y, n i (r j u y) = n i u) (a : ℝ≥0) {δ x η : ℝ} {w : Fin T → X → X → ℝ≥0}
    (hw : ∀ j, Measurable (uncurry (w j))) (hw1 : ∀ j u, Weight ν δ (w j u)) (hδ : 0 < δ) (hx : 0 < T → 0 < x ∧ x < 1)
    (hη : 0 < η) (hη1 : η < 1) (fin : ∫⁻ u, (a * ∏ i, n i u : ℝ≥0) ∂ν ≠ ∞) {Ψ : X → ℝ}
    (hΨ : ∀ u, Ψ u = √((a * ∏ i, n i u : ℝ≥0) : ℝ)) :
    ∫⁻ u, (a * ∏ i, n i u : ℝ≥0) ∂ν ≤ ENNReal.ofReal (((1 + η) / (1 - η)) ^ (2 * T) / (1 - x) ^ T) * a *
        ∏ j, ∫⁻ u, ∫⁻ y, w j u y * n j (r j u y) ∂ν ∂ν +
      ENNReal.ofReal ((1 + T * (T + 1) / η ^ 2) / 2) * ∫⁻ u, ∫⁻ y, ENNReal.ofReal ((Ψ u - Ψ y) ^ 2) ∂ν ∂ν +
      ENNReal.ofReal (T * ((1 + 1 / √δ) ^ 2 / x) / (1 - η) ^ 2 / 2) *
        ∑ j, ∫⁻ u, ∫⁻ y, ENNReal.ofReal ((Ψ u - Ψ (r j u y)) ^ 2) ∂ν ∂ν := by
  rcases T with _ | t
  · simp
  obtain ⟨hx0, hx1⟩ := hx t.succ_pos
  have h1 : 0 < 1 - η := sub_pos.2 hη1
  have mΨ : Measurable Ψ := by
    rw [funext hΨ]; exact (measurable_const.mul (Finset.measurable_prod _ fun i _ => hn i)).coe_nnreal_real.sqrt
  have sq : ∀ u, ENNReal.ofReal (Ψ u ^ 2) = (a * ∏ i, n i u : ℝ≥0) := fun u => by
    rw [hΨ, sq_sqrt (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal]
  have hL : MemLp Ψ 2 ν := memLp_of ν mΨ (by simpa only [sq] using fin)
  set m := ∫ u, Ψ u ∂ν with hmd
  set V := ENNReal.ofReal (Var[Ψ; ν])
  have tot : ∫⁻ u, (a * ∏ i, n i u : ℝ≥0) ∂ν = V + ENNReal.ofReal (m ^ 2) := by simpa only [sub_zero, sq] using split ν hL 0
  have hV : ∫⁻ u, ENNReal.ofReal ((Ψ u - m) ^ 2) ∂ν = V := by rw [split ν hL m, ← hmd]; simp [V]
  have half : ∀ (c : ℝ) (z : ℝ≥0∞), ENNReal.ofReal (c / 2) * (2 * z) = ENNReal.ofReal c * z := fun c z => by
    rw [← mul_assoc, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul' zero_le_two, div_mul_cancel₀ _ two_ne_zero]
  rw [tot, pair_eq ν hL, half, ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one, add_mul, one_mul]
  rcases (show 0 ≤ m from integral_nonneg fun u => hΨ u ▸ sqrt_nonneg _).eq_or_lt with hm | hm
  · rw [← hm]; simpa using le_add_right (le_add_left le_self_add)
  have mr : ∀ j, Measurable fun p : X × X => Ψ (r j p.1 p.2) := fun j => mΨ.comp (hr j).measurable
  have two : ∀ j {φ : X → ℝ≥0∞}, Measurable φ → ∫⁻ u, ∫⁻ y, φ (r j u y) ∂ν ∂ν = ∫⁻ u, φ u ∂ν := fun j φ hφ => by
    rw [← (hr j).lintegral_comp hφ, lintegral_prod _ (by exact (hφ.comp (hr j).measurable).aemeasurable)]
  have aeL : ∀ᵐ u ∂ν, ∀ j, MemLp (fun y => Ψ (r j u y)) 2 ν := ae_all_iff.2 fun j => by
    refine (ae_lt_top ((mr j).pow_const 2).ennreal_ofReal.lintegral_prod_right' ?_).mono fun u hu =>
      memLp_of ν ((mr j).comp measurable_prodMk_left) hu.ne
    rw [two j (φ := fun u => ENNReal.ofReal (Ψ u ^ 2)) (mΨ.pow_const 2).ennreal_ofReal]
    simpa only [sq] using fin
  let g : Fin (t + 1) → X → ℝ := fun j u => ∫ y, Ψ (r j u y) ∂ν
  have mg : ∀ j, Measurable (g j) := fun j => (mr j).stronglyMeasurable.integral_prod_right'.measurable
  let v : Fin (t + 1) → X → ℝ≥0∞ := fun j u => ∫⁻ y, ∫⁻ y', ENNReal.ofReal ((Ψ (r j u y) - Ψ (r j u y')) ^ 2) ∂ν ∂ν
  have mv : ∀ j, Measurable (v j) := fun j => by
    have : Measurable fun q : (X × X) × X => ENNReal.ofReal ((Ψ (r j q.1.1 q.1.2) - Ψ (r j q.1.1 q.2)) ^ 2) :=
      ((((mr j).comp measurable_fst).sub ((mr j).comp (measurable_fst.fst.prodMk measurable_snd))).pow_const 2).ennreal_ofReal
    exact this.lintegral_prod_right'.lintegral_prod_right'
  have iv : ∀ j, ∫⁻ u, v j u ∂ν = ∫⁻ u, ∫⁻ y, ENNReal.ofReal ((Ψ u - Ψ (r j u y)) ^ 2) ∂ν ∂ν := fun j => by
    refine Eq.trans ?_ (two j (φ := fun u => ∫⁻ y, ENNReal.ofReal ((Ψ u - Ψ (r j u y)) ^ 2) ∂ν)
      (((mΨ.comp measurable_fst).sub (mr j)).pow_const 2).ennreal_ofReal.lintegral_prod_right')
    simp only [v, hrr]
  have ig : ∀ j, ∫⁻ u, ENNReal.ofReal ((g j u - m) ^ 2) ∂ν ≤ V := fun j => by
    rw [← hV, ← two j ((mΨ.sub_const m).pow_const 2).ennreal_ofReal]
    exact lintegral_mono_ae (aeL.mono fun u hu => le_add_self.trans (split ν (hu j) m).ge)
  set k := ENNReal.ofReal (1 / (η * m) ^ 2)
  set l := ENNReal.ofReal ((1 + 1 / √δ) ^ 2 / x / ((1 - η) * m) ^ 2 / 2) with hl
  let y : X → ℝ≥0∞ := fun u => k * ENNReal.ofReal ((Ψ u - m) ^ 2) + ∑ j, k * ENNReal.ofReal ((g j u - m) ^ 2) + ∑ j, l * v j u
  have m1 := ((mΨ.sub_const m).pow_const 2).ennreal_ofReal.const_mul k
  have m2 := fun j => (((mg j).sub_const m).pow_const 2).ennreal_ofReal.const_mul k
  have m3 := fun j => (mv j).const_mul l
  have near : ∀ s : ℝ, k * ENNReal.ofReal ((s - m) ^ 2) < 1 → (1 - η) * m ≤ s ∧ s ≤ (1 + η) * m := fun s hs => by
    rw [← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_lt_one, one_div, inv_mul_lt_one₀ (by positivity)] at hs
    have := abs_lt.1 (abs_lt_of_sq_lt_sq hs (by positivity))
    constructor <;> linarith [this.1, this.2]
  have main := holder ν t.succ_pos (A := fun j u => ∫⁻ y, w j u y * n j (r j u y) ∂ν)
    (fun j => ((hw j).coe_nnreal_ennreal.mul ((hn j).comp (hr j).measurable).coe_nnreal_ennreal).lintegral_prod_right')
    (y := y) ((m1.add (Finset.measurable_sum _ fun j _ => m2 j)).add (Finset.measurable_sum _ fun j _ => m3 j))
    (ENNReal.ofReal (m ^ 2)) (ENNReal.ofReal (((1 + η) / (1 - η)) ^ (2 * (t + 1)) / (1 - x) ^ (t + 1)) * a)
    (aeL.mono fun u hu => by
      rcases le_or_gt 1 (y u) with hy | hy
      · rw [tsub_eq_zero_of_le hy]; simp
      have n1 := near _ ((le_self_add.trans le_self_add).trans_lt hy)
      have p1 : 0 < Ψ u := (mul_pos h1 hm).trans_le n1.1
      have e0 : ((a * ∏ i, n i u : ℝ≥0) : ℝ) = Ψ u ^ 2 := by rw [hΨ, sq_sqrt (NNReal.coe_nonneg _)]
      refine point hm hη hη1 hx1 a (fun i => n i u) (NNReal.coe_ne_zero.1 (e0 ▸ by positivity))
        (e0 ▸ pow_le_pow_left₀ p1.le n1.2 2) fun j => ?_
      have n2 := near _ (((single_le_sum (f := fun j => k * ENNReal.ofReal ((g j u - m) ^ 2)) (fun _ _ => zero_le)
        (mem_univ j)).trans (le_add_self.trans le_self_add)).trans_lt hy)
      have e : (fun y => Ψ (r j u y)) = fun y => √(((a * ∏ i ∈ univ.erase j, n i u) * n j (r j u y) : ℝ≥0) : ℝ) := by
        funext y
        rw [hΨ, mul_assoc, ← prod_erase_mul _ _ (mem_univ j), prod_congr rfl fun i h => hi j i (ne_of_mem_erase h) u y]
      have o := one ν hδ hx0 hx1 ((hn j).comp ((hr j).measurable.comp measurable_prodMk_left)) (hw1 j u) _ (e ▸ hu j)
      refine (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) n2.1 2)).trans ?_
      simp only [g, e]
      refine o.trans (add_le_add_right ?_ _)
      refine le_trans (le_of_eq ?_) (mul_le_mul_right ((single_le_sum (f := fun j => l * v j u) (fun _ _ => zero_le)
        (mem_univ j)).trans le_add_self) _)
      simp only [v]
      rw [pair_eq ν (hu j), hl, half, ← mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg _), mul_div_cancel₀ _ (by positivity), e]
      rfl)
  rw [add_comm V, add_assoc, add_assoc, add_comm V, ← add_assoc]
  refine add_le_add_left (main.trans ?_) _
  refine add_le_add_right ?_ _
  rw [lintegral_add_right _ (Finset.measurable_sum _ fun j _ => m3 j), lintegral_add_left m1,
    lintegral_finsetSum _ fun j _ => m2 j, lintegral_finsetSum _ fun j _ => m3 j]
  have ck : ∀ φ : X → ℝ≥0∞, ∫⁻ u, k * φ u ∂ν = k * ∫⁻ u, φ u ∂ν := fun φ => lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  have cl : ∀ φ : X → ℝ≥0∞, ∫⁻ u, l * φ u ∂ν = l * ∫⁻ u, φ u ∂ν := fun φ => lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  simp_rw [ck, cl, iv, hV, ← mul_sum]
  rw [mul_add, mul_add]
  refine add_le_add ?_ (le_of_eq ?_)
  · have : k * V + k * ∑ j, ∫⁻ u, ENNReal.ofReal ((g j u - m) ^ 2) ∂ν ≤ k * (((t + 1 : ℕ) + 1) * V) := by
      rw [← mul_add, add_mul, one_mul, add_comm V]
      exact mul_le_mul_right (add_le_add_left ((sum_le_sum fun j _ => ig j).trans_eq (by simp)) _) _
    refine (mul_le_mul_right (mul_le_mul_right this _) _).trans_eq ?_
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by positivity) zero_le_one, ← mul_assoc,
      ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 2; field_simp
  · rw [← ENNReal.ofReal_natCast, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 2; field_simp

end LowerBounds.Reject.AnyLaw.Shares.Join
