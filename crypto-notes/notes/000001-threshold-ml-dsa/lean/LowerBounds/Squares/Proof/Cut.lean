import LowerBounds.Squares.Proof.Attempts

/-!
# The cut to short shifts

The logarithm of the ratio of densities of the mixture is a test function. On short shifts the proof's loss bounds its
mean, and on long shifts it is at most a quadratic in the shift.
-/

set_option linter.unusedSectionVars false

noncomputable section

namespace LowerBounds.Squares.Data

open MeasureTheory ProbabilityTheory InformationTheory Classical
open scoped ENNReal NNReal

variable {J n Run View : Type} [Fintype J] [Fintype n] [Fintype Run] [Fintype View] [MeasurableSpace Run]
  [DiscreteMeasurableSpace Run] [MeasurableSpace View] [DiscreteMeasurableSpace View] (D : Data J n Run View)

def fR (p : (View × (J → Bool)) × (J × n → ℝ)) : ℝ :=
  ∑ r, if D.tag r = p.1 then D.W r * Real.exp (ellN (D.yL r) (D.bL (D.tag r)) D.cL p.2) else 0
def gR (p : (View × (J → Bool)) × (J × n → ℝ)) : ℝ :=
  ∑ r, if D.tag r = p.1 then D.W r * Real.exp (barLog (D.aL (D.tag r)) (D.bL (D.tag r)) D.cL D.h (D.yL r) p.2) else 0
def capF (q : ((View × (J → Bool)) × (J × n → ℝ)) × (J × n → ℝ)) : ℝ :=
  ∑ j, if q.1.1.2 j then blockCap D.a D.b D.s D.h (D.fwd q.2 j) else 0
def psi (N : ℝ) (q : ((View × (J → Bool)) × (J × n → ℝ)) × (J × n → ℝ)) : ℝ :=
  max (Real.log (D.fR (absorb q) / D.gR q.1)) (-N)

@[fun_prop] lemma measurable_fR : Measurable D.fR :=
  measurable_from_prod_countable_right fun l => Finset.measurable_sum _ fun r _ => by
    simp only; split_ifs <;> fun_prop
@[fun_prop] lemma measurable_gR : Measurable D.gR :=
  measurable_from_prod_countable_right fun l => Finset.measurable_sum _ fun r _ => by
    simp only; split_ifs <;> fun_prop
@[fun_prop] lemma measurable_capF : Measurable D.capF :=
  Finset.measurable_sum _ fun j _ => Measurable.ite (measurableSet_eq_fun (by fun_prop) measurable_const)
    (by fun_prop) measurable_const
@[fun_prop] lemma measurable_psi (N : ℝ) : Measurable (D.psi N) := by
  have := measurable_absorb (A := View × (J → Bool)) (G := J × n → ℝ)
  unfold psi; fun_prop

lemma capF_nonneg (q) : 0 ≤ D.capF q :=
  Finset.sum_nonneg fun j _ => by split_ifs; exacts [blockCap_nonneg _, le_rfl]

variable {D} (G : D.Good)
include G

lemma fR_nonneg (p) : 0 ≤ D.fR p := Finset.sum_nonneg fun r _ => by
  split_ifs; exacts [mul_nonneg (W_nonneg G r) (Real.exp_pos _).le, le_rfl]
lemma gR_nonneg (p) : 0 ≤ D.gR p := Finset.sum_nonneg fun r _ => by
  split_ifs; exacts [mul_nonneg (W_nonneg G r) (Real.exp_pos _).le, le_rfl]

lemma dens_eq (p) : dens D.W D.tag D.yL D.bL D.cL p = ENNReal.ofReal (D.fR p) := by
  rw [fR, ENNReal.ofReal_sum_of_nonneg fun r _ => by
    split_ifs; exacts [mul_nonneg (W_nonneg G r) (Real.exp_pos _).le, le_rfl]]
  exact Finset.sum_congr rfl fun r _ => by split_ifs <;> simp

lemma lintegral_fR (p : (View × (J → Bool)) × (J × n → ℝ)) :
    ∫⁻ w, ENNReal.ofReal (D.fR (p.1, p.2 + w)) ∂noise D.cL D.h = ENNReal.ofReal (D.gR p) := by
  simp_rw [← dens_eq G, dens, mix]
  rw [gR, ENNReal.ofReal_sum_of_nonneg fun r _ => by
    split_ifs; exacts [mul_nonneg (W_nonneg G r) (Real.exp_pos _).le, le_rfl],
    lintegral_finsetSum _ fun r _ => by split_ifs <;> fun_prop]
  refine Finset.sum_congr rfl fun r _ => ?_
  split_ifs
  · simp_rw [ENNReal.ofReal_mul (W_nonneg G r)]
    rw [lintegral_const_mul _ (by fun_prop), lintegral_bar (bL_pos G _) (aL_add G _) G.hh]
  · simp

lemma fR_le (q) : D.fR (absorb q) ≤ Real.exp (D.capF q) * D.gR q.1 := by
  change D.fR (q.1.1, q.1.2 + q.2) ≤ _
  simp only [fR, gR, Finset.mul_sum]
  refine Finset.sum_le_sum fun r _ => ?_
  by_cases hr : D.tag r = q.1.1
  swap; · simp [hr]
  simp only [if_pos hr]
  rw [ellN_bar (bL_pos G _) (aL_add G _) G.hh, Real.exp_add, mul_left_comm (Real.exp (D.capF q)),
    mul_comm (Real.exp (D.capF q))]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le)
    (W_nonneg G r)
  rw [ellN, Fintype.sum_prod_type, capF, ← hr]
  refine Finset.sum_le_sum fun j _ => ?_
  by_cases hj : r.2 j
  · simp only [tag, hj, if_true, blockCap]
    refine Finset.sum_le_sum fun i _ => (ell_bar_le (bL_pos G _) (aL_add G _) G.hh _ _ _ _).trans (le_of_eq ?_)
    have h1 : (0 : ℝ) < D.a i := G.ha i
    have h2 : (0 : ℝ) < D.c i := c_pos' G i
    have h3 : (0 : ℝ) < D.h := G.hh
    simp only [aL, bL, cL, hj, if_true, fwd, G.hs]
    push_cast
    field_simp
  · simp only [tag, hj]
    exact le_of_eq (Finset.sum_eq_zero fun i _ => ell_bar_idle (bL_pos G _) (aL_add G _) G.hh _ _ _ _
      (by simp [aL, hj]) (by simp [yL, keep, Function.uncurry, hj]))

lemma log_ratio_le (q) : Real.log (D.fR (absorb q) / D.gR q.1) ≤ D.capF q := by
  rcases (div_nonneg (fR_nonneg G (absorb q)) (gR_nonneg G q.1)).eq_or_lt with h | h
  · rw [← h, Real.log_zero]; exact D.capF_nonneg q
  · rw [Real.log_le_iff_le_exp h]
    exact div_le_of_le_mul₀ (gR_nonneg G _) (Real.exp_pos _).le (fR_le G q)

lemma fR_congr (l) {z z' : J × n → ℝ} (h : ∀ q, l.2 q.1 → z q = z' q) : D.fR (l, z) = D.fR (l, z') := by
  refine Finset.sum_congr rfl fun r _ => ?_
  split_ifs with hr
  swap; · rfl
  congr 2
  refine Finset.sum_congr rfl fun q _ => ?_
  by_cases hq : r.2 q.1
  · simp only [h q (by rw [← show D.tag r = l from hr]; exact hq)]
  · have : (0 : ℝ) < D.c q.2 := c_pos' G _
    simp [ell, yL, keep, Function.uncurry, bL, cL, tag, hq]

lemma psi_mask (N : ℝ) (l z w) : D.psi N ((l, mask l.2 z), w) = D.psi N ((l, z), w) := by
  have e1 : ∀ w, D.fR (l, mask l.2 z + w) = D.fR (l, z + w) := fun w =>
    fR_congr G l fun q hq => by simp [mask, hq]
  have e2 : D.gR (l, mask l.2 z) = D.gR (l, z) := by
    rw [← ENNReal.ofReal_eq_ofReal_iff (gR_nonneg G _) (gR_nonneg G _), ← lintegral_fR G, ← lintegral_fR G]
    simp only [e1]
  simp only [psi, absorb, e1, e2]

lemma psi_mask' (N : ℝ) (l z w) : D.psi N ((l, z), mask l.2 w) = D.psi N ((l, z), w) := by
  have e1 : D.fR (l, z + mask l.2 w) = D.fR (l, z + w) := fR_congr G l fun q hq => by simp [mask, hq]
  simp only [psi, absorb, e1]

lemma lintegral_exp_psi (N : ℝ) (p) :
    ∫⁻ w, ENNReal.ofReal (Real.exp (D.psi N (p, w))) ∂noise D.cL D.h ≤ 1 + ENNReal.ofReal (Real.exp (-N)) := by
  rcases (gR_nonneg G p).eq_or_lt with h | h
  · refine (lintegral_mono (g := fun _ => 1 + ENNReal.ofReal (Real.exp (-N))) fun w => ?_).trans (by simp)
    simp only [psi, ← h, div_zero, Real.log_zero]
    rcases le_total 0 (-N) with g | g
    · rw [max_eq_right g]; exact le_add_self
    · simp [max_eq_left g]
  · have e : ∀ w, ENNReal.ofReal (Real.exp (D.psi N (p, w))) ≤
        ENNReal.ofReal (D.fR (p.1, p.2 + w)) * ENNReal.ofReal (D.gR p)⁻¹ + ENNReal.ofReal (Real.exp (-N)) := by
      intro w
      have pos : 0 < D.fR (p.1, p.2 + w) := by
        obtain ⟨r, -, hr⟩ := Finset.exists_ne_zero_of_sum_ne_zero h.ne'
        refine Finset.sum_pos' (fun r _ => by
          split_ifs; exacts [mul_nonneg (W_nonneg G r) (Real.exp_pos _).le, le_rfl]) ⟨r, Finset.mem_univ _, ?_⟩
        split_ifs at hr ⊢
        · exact mul_pos ((W_nonneg G r).lt_of_ne' (left_ne_zero_of_mul hr)) (Real.exp_pos _)
        · exact absurd rfl hr
      rw [← ENNReal.ofReal_mul pos.le, ← div_eq_mul_inv]
      simp only [psi, absorb]
      rcases le_total (Real.log (D.fR (p.1, p.2 + w) / D.gR p)) (-N) with g | g
      · rw [max_eq_right g]; exact le_add_self
      · rw [max_eq_left g, Real.exp_log (div_pos pos h)]; exact le_self_add
    refine (lintegral_mono e).trans (le_of_eq ?_)
    rw [lintegral_add_right _ measurable_const, lintegral_mul_const _ (by fun_prop), lintegral_fR G,
      ← ENNReal.ofReal_mul h.le, mul_inv_cancel₀ h.ne']
    simp

lemma view_prob [IsProbabilityMeasure D.P] {ν : J → n → ℝ} (hν : ν ∈ D.allShort) :
    IsProbabilityMeasure (viewDist D.P D.shown D.x D.a D.b D.p ν) := by
  constructor
  have := lintegral_view (D := D) ν (φ := fun _ => 1) measurable_const
  simp only [lintegral_const, measure_univ, mul_one, one_mul, Fintype.sum_prod_type, ← Finset.mul_sum] at this
  rw [this]
  have e : ∀ r, ∑ Λ : J → Bool, ∏ j, ENNReal.ofReal (D.coef r j (Λ j) (ν j)) = 1 := fun r => by
    rw [sum_pattern fun j t => ENNReal.ofReal (D.coef r j t (ν j))]
    refine Finset.prod_eq_one fun j _ => ?_
    have h1 := icoef_nonneg G r j true (ν j)
    have h2 := icoef_nonneg G r j false (ν j)
    rw [Set.indicator_of_mem (hν j trivial)] at h1 h2
    rw [← ENNReal.ofReal_add h1 h2]
    simp [coef]
  simp [e]

omit G in
/-- What the proof's guarantee says about bounded test functions. -/
def Tested (D : Data J n Run View) (Ω : Measure (View × (J → Bool × (n → ℝ)))) (α β γ T : ℝ) : Prop :=
  ∀ ν ∈ D.allShort, ∀ N, 0 ≤ N → ∀ ψ : View × (J → Bool × (n → ℝ)) → ℝ, Measurable ψ → (∀ o, -N ≤ ψ o) →
    (∀ o, ψ o ≤ T) → ∫⁻ o, ENNReal.ofReal (ψ o + N) ∂viewDist D.P D.shown D.x D.a D.b D.p ν + ENNReal.ofReal α ≤
      ENNReal.ofReal (β + N) + ENNReal.ofReal γ * ∫⁻ o, ENNReal.ofReal (Real.exp (ψ o)) ∂Ω

/-- The divergence of the mixture is at most what the guarantee allows, and the mean cap on long shifts. -/
lemma klDiv_Q_le [IsProbabilityMeasure D.P] (Ω : Measure (View × (J → Bool × (n → ℝ)))) [IsProbabilityMeasure Ω]
    {α β γ T : ℝ} (hβ : 0 ≤ β) (loss : D.Tested Ω α β γ T)
    (hT : ∀ ν ∈ D.allShort, ∑ j, blockCap D.a D.b D.s D.h (ν j) ≤ T) {N : ℝ} (hN : 0 ≤ N) :
    klDiv D.Q ((sumDist (noise D.cL) Measure.count (dens D.W D.tag D.yL D.bL D.cL) 1 D.h).prod (noise D.cL D.h)) +
        ENNReal.ofReal α * D.prior D.allShort ≤
      ENNReal.ofReal β + ENNReal.ofReal γ * (1 + ENNReal.ofReal (Real.exp (-N))) +
        ∫⁻ q, {q | D.passShort q}ᶜ.indicator (fun q => ENNReal.ofReal (D.capF q)) q ∂D.Q := by
  have am := measurable_absorb (A := View × (J → Bool)) (G := J × n → ℝ)
  have dm := measurable_dens D.W D.tag D.yL D.bL D.cL
  have pm := D.measurableSet_passShort
  have fin := finite_sumDist_dens (h := D.h) D.tag D.yL (bL_pos G) (aL_add G) (W_nonneg G)
  have finQ : IsFiniteMeasure D.Q :=
    finite_pieceDist Measure.count (noise_add D.cL) dm (T := 1 + D.h) (add_zero _)
  set ρ := ((Measure.count : Measure (View × (J → Bool))).prod (noise D.cL 1)).prod (noise D.cL D.h) with hρ
  have eQ : D.Q = ρ.withDensity fun q => ENNReal.ofReal (D.fR (absorb q)) := by
    rw [Q, pieceDist, smooth_dens_zero]; congr 1; funext q; exact dens_eq G _
  have eR : (sumDist (noise D.cL) Measure.count (dens D.W D.tag D.yL D.bL D.cL) 1 D.h).prod (noise D.cL D.h) =
      ρ.withDensity fun q => ENNReal.ofReal (D.gR q.1) := by
    rw [sumDist, prod_withDensity_left (measurable_smooth dm _)]
    congr 1; funext q
    rw [← lintegral_fR G, smooth]
    simp only [dens_eq G]
  have mass : (ρ.withDensity fun q => ENNReal.ofReal (D.gR q.1)) Set.univ =
      (ρ.withDensity fun q => ENNReal.ofReal (D.fR (absorb q))) Set.univ := by
    rw [← eQ, ← eR, ← Measure.fst_univ (ρ := D.Q), ← Measure.fst_univ (ρ := Measure.prod _ _), Measure.fst_prod, Q, fst_pieceDist _ (noise_add D.cL) dm, add_zero]
  have fin' : IsFiniteMeasure (ρ.withDensity fun q => ENNReal.ofReal (D.fR (absorb q))) := eQ ▸ finQ
  have lo : ∀ q, -N ≤ D.psi N q := fun q => le_max_right _ _
  have up := klDiv_le_of_log_le ρ (f := fun q => D.fR (absorb q)) (g := fun q => D.gR q.1)
    (N := fun q => if D.passShort q then N else 0) (χ := fun q => if D.passShort q then D.psi N q + N else D.capF q)
    (by fun_prop) (by fun_prop) (Measurable.ite pm measurable_const measurable_const)
    (Measurable.ite pm (by fun_prop) (by fun_prop)) (fun q => fR_nonneg G _) (fun q => gR_nonneg G _)
    (fun q => by split_ifs; exacts [hN, le_rfl]) (fun q => by split_ifs; exacts [by linarith [lo q], D.capF_nonneg q])
    (fun q hq => le_antisymm (by simpa [hq] using fR_le G q) (fR_nonneg G _))
    (fun q => by
      split_ifs
      · exact add_le_add (le_max_left _ _) le_rfl
      · simpa using log_ratio_le G q) mass
  rw [← eQ, ← eR] at up
  set u := D.prior D.allShort with hu
  have e1 : ∫⁻ q, ENNReal.ofReal (if D.passShort q then N else 0) ∂D.Q = ENNReal.ofReal N * u := by
    have := real_eq_mixture G (φ := fun _ => ENNReal.ofReal N) measurable_const (fun _ _ _ => rfl) fun _ _ _ => rfl
    rw [setLIntegral_congr_fun D.measurableSet_allShort (g := fun _ => ENNReal.ofReal N) (fun ν hν => by
      have := view_prob G hν; simp), setLIntegral_const] at this
    rw [this]
    refine lintegral_congr fun q => ?_
    by_cases hq : D.passShort q <;> simp [hq]
  have e2 : ∫⁻ q, ENNReal.ofReal (if D.passShort q then D.psi N q + N else D.capF q) ∂D.Q =
      ∫⁻ q, {q | D.passShort q}.indicator (fun q => ENNReal.ofReal (D.psi N q + N)) q ∂D.Q +
        ∫⁻ q, {q | D.passShort q}ᶜ.indicator (fun q => ENNReal.ofReal (D.capF q)) q ∂D.Q := by
    rw [← lintegral_add_left (Measurable.indicator (by fun_prop) pm)]
    refine lintegral_congr fun q => ?_
    by_cases hq : D.passShort q <;> simp [hq]
  have e3 := real_eq_mixture G (φ := fun q => ENNReal.ofReal (D.psi N q + N)) (by fun_prop)
    (fun l z w => by rw [psi_mask G]) fun l z w => by rw [psi_mask' G]
  have m4 : Measurable fun q : (J → n → ℝ) × (View × (J → Bool × (n → ℝ))) =>
      ENNReal.ofReal (Real.exp (D.psi N (read q.2, D.backF q.1))) := by fun_prop
  have e4 : ∫⁻ ν in D.allShort, ∫⁻ o, ENNReal.ofReal (Real.exp (D.psi N (read o, D.backF ν))) ∂Ω ∂D.prior ≤
      1 + ENNReal.ofReal (Real.exp (-N)) := by
    refine (setLIntegral_le_lintegral _ _).trans ?_
    rw [lintegral_lintegral_swap m4.aemeasurable]
    refine (lintegral_mono (g := fun _ => 1 + ENNReal.ofReal (Real.exp (-N))) fun o => ?_).trans (by simp)
    have := lintegral_exp_psi G N (read o)
    rwa [← prior_map G, lintegral_map (by fun_prop) (by fun_prop)] at this
  have e5 : ∫⁻ q, {q | D.passShort q}.indicator (fun q => ENNReal.ofReal (D.psi N q + N)) q ∂D.Q +
      ENNReal.ofReal α * u ≤ ENNReal.ofReal (β + N) * u + ENNReal.ofReal γ * (1 + ENNReal.ofReal (Real.exp (-N))) := by
    rw [← e3, hu, ← setLIntegral_const, ← lintegral_add_right _ measurable_const, ← setLIntegral_const]
    refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_right e4 _))
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_add_left measurable_const]
    refine setLIntegral_mono' D.measurableSet_allShort fun ν hν => ?_
    refine loss ν hν N hN (fun o => D.psi N (read o, D.backF ν)) (by fun_prop) (fun o => lo _) fun o => ?_
    refine le_trans (max_le (log_ratio_le G _) ((neg_nonpos.mpr hN).trans (D.capF_nonneg _))) (le_trans ?_ (hT ν hν))
    simp only [capF, fwd_backF G]
    exact Finset.sum_le_sum fun j _ => by split_ifs; exacts [le_rfl, blockCap_nonneg _]
  have u1 : u ≤ 1 := prob_le_one
  have ut : ENNReal.ofReal N * u ≠ ∞ := by finiteness
  rw [e1, e2] at up
  rw [← ENNReal.add_le_add_iff_right ut, add_right_comm]
  refine (add_le_add up le_rfl).trans ?_
  rw [add_right_comm]
  refine (add_le_add e5 le_rfl).trans ?_
  rw [ENNReal.ofReal_add hβ hN, add_mul]
  calc _ ≤ ENNReal.ofReal β * 1 + ENNReal.ofReal N * u + ENNReal.ofReal γ * (1 + ENNReal.ofReal (Real.exp (-N))) +
        ∫⁻ q, {q | D.passShort q}ᶜ.indicator (fun q => ENNReal.ofReal (D.capF q)) q ∂D.Q := by gcongr
    _ = _ := by ring

lemma tested_of_klDiv [IsProbabilityMeasure D.P] (Ω : Measure (View × (J → Bool × (n → ℝ)))) [IsProbabilityMeasure Ω]
    {L : ℝ} (hL : 0 ≤ L) (loss : ∀ ν ∈ D.allShort, klDiv (viewDist D.P D.shown D.x D.a D.b D.p ν) Ω ≤ ENNReal.ofReal L)
    (T : ℝ) : D.Tested Ω 1 L 1 T := fun ν hν N hN ψ hψ lo hi => by
  have := view_prob G hν
  simpa using test_lintegral _ Ω hL hN (loss ν hν) hψ lo hi

lemma tested_of_events [IsProbabilityMeasure D.P] (Ω : Measure (View × (J → Bool × (n → ℝ)))) [IsProbabilityMeasure Ω]
    {C ι ε T : ℝ} (hC : 0 ≤ C) (hι : 0 < ι) (hι1 : ι ≤ 1) (hε : 0 ≤ ε) (hT : 0 ≤ T)
    (loss : ∀ ν ∈ D.allShort, ∀ E, MeasurableSet E →
      (viewDist D.P D.shown D.x D.a D.b D.p ν).real E ≤ C * Ω.real E ^ ι + ε) :
    D.Tested Ω 0 (C * (1 - ι) / ι + ε * T) C T := fun ν hν N hN ψ hψ _ hi => by
  have := view_prob G hν
  simpa using event_lintegral _ Ω hC hι hι1 hε hN hT (loss ν hν) hψ hi

end LowerBounds.Squares.Data

end
