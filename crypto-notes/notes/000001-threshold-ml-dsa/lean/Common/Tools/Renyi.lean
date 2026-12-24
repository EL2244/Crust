import Common.Tools.Ratio
/-! # Rényi divergence

`renyi a p p'` is `∑ p^a / p'^(a - 1)`. The lemmas go through the weighted sum `renyiWith`, for which the chain rule is
one line. -/
noncomputable section
namespace Common
open Classical Finset Function
open scoped ENNReal
variable {β γ : Type} {a : ℝ}

/-! ## Inequalities of Hölder and Jensen for sums -/
/-- Hölder's inequality with the weights `θ` and `1 - θ`. -/
theorem holder (x y : β → ℝ≥0∞) {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1) :
    ∑' b, x b ^ θ * y b ^ (1 - θ) ≤ (∑' b, x b) ^ θ * (∑' b, y b) ^ (1 - θ) := by
  have h2 : 0 < 1 - θ := by linarith
  have c : (θ⁻¹).HolderConjugate (1 - θ)⁻¹ := Real.HolderConjugate.inv_one_sub_inv h0 h1
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun s => (ENNReal.inner_le_Lp_mul_Lq s (fun b => x b ^ θ) (fun b => y b ^ (1 - θ)) c).trans ?_
  simp only [ENNReal.rpow_rpow_inv h0.ne', ENNReal.rpow_rpow_inv h2.ne', one_div, inv_inv]
  gcongr <;> exact ENNReal.sum_le_tsum s
theorem split_rpow {x : ℝ≥0∞} (hx : x ≠ ⊤) {θ : ℝ} (h0 : 0 < θ) : x ^ θ * x ^ (1 - θ) = x := by
  by_cases z : x = 0
  · simp [z, h0]
  · rw [← ENNReal.rpow_add _ _ z hx]; simp
/-- Jensen's inequality for a concave power. -/
theorem mean_rpow_le (P : PMF β) (y : β → ℝ≥0∞) {θ : ℝ} (h0 : 0 < θ) (h1 : θ ≤ 1) :
    mean P (fun b => y b ^ θ) ≤ mean P y ^ θ := by
  rcases h1.eq_or_lt with rfl | h1
  · simp
  have := holder (fun b => P b * y b) P h0 h1
  rw [P.tsum_coe, ENNReal.one_rpow, mul_one] at this
  refine le_trans (le_of_eq (tsum_congr fun b => ?_)) this
  rw [ENNReal.mul_rpow_of_nonneg _ _ h0.le, mul_right_comm, split_rpow (P.apply_ne_top b) h0]
/-- Hölder's inequality for means. -/
theorem holder_mean (P : PMF β) (x y : β → ℝ≥0∞) {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1) :
    mean P (fun b => x b ^ θ * y b ^ (1 - θ)) ≤ mean P x ^ θ * mean P y ^ (1 - θ) := by
  refine le_trans (le_of_eq (tsum_congr fun b => ?_)) (holder (fun b => P b * x b) (fun b => P b * y b) h0 h1)
  rw [ENNReal.mul_rpow_of_nonneg _ _ h0.le, ENNReal.mul_rpow_of_nonneg _ _ (by linarith), mul_mul_mul_comm,
    split_rpow (P.apply_ne_top b) h0]
/-- A term of the sum, raised to `1/a`, gives back `x` against `y`. -/
theorem root_term {a : ℝ} (ha : 1 < a) (x : ℝ≥0∞) {y : ℝ≥0∞} (hy : y ≠ ⊤) :
    x ≤ (x ^ a * y ^ (1 - a)) ^ a⁻¹ * y ^ (1 - a⁻¹) ∨ (y = 0 ∧ x ^ a * y ^ (1 - a) = ⊤) := by
  have a0 : 0 < a := by linarith
  by_cases z : y = 0
  · by_cases zx : x = 0
    · exact .inl (by simp [zx])
    · refine .inr ⟨z, ?_⟩
      rw [z, ENNReal.zero_rpow_of_neg (by linarith), ENNReal.mul_top (by simp [zx, a0, a0.le])]
  · refine .inl (le_of_eq ?_)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ENNReal.rpow_rpow_inv a0.ne', ← ENNReal.rpow_mul, mul_assoc,
      ← ENNReal.rpow_add _ _ z hy, show (1 - a) * a⁻¹ + (1 - a⁻¹) = 0 by field_simp; ring, ENNReal.rpow_zero, mul_one]
/-- The map `(x, y) ↦ x^a y^(1 - a)` is subadditive. -/
theorem subadd {a : ℝ} (ha : 1 < a) (x y : β → ℝ≥0∞) (hy : ∑' b, y b ≠ ⊤) :
    (∑' b, x b) ^ a * (∑' b, y b) ^ (1 - a) ≤ ∑' b, x b ^ a * y b ^ (1 - a) := by
  have a0 : 0 < a := by linarith
  by_cases t : ∑' b, x b ^ a * y b ^ (1 - a) = ⊤
  · simp [t]
  have hb (b) : x b ≤ (x b ^ a * y b ^ (1 - a)) ^ a⁻¹ * y b ^ (1 - a⁻¹) :=
    (root_term ha (x b) (ne_top_of_le_ne_top hy (ENNReal.le_tsum b))).resolve_right fun h =>
      t (top_le_iff.1 (h.2 ▸ ENNReal.le_tsum (f := fun b => x b ^ a * y b ^ (1 - a)) b))
  have h := (ENNReal.tsum_le_tsum hb).trans (holder _ y (inv_pos.2 a0) (inv_lt_one_of_one_lt₀ ha))
  by_cases z : ∑' b, y b = 0
  · rw [z, ENNReal.zero_rpow_of_pos (by simpa using inv_lt_one_of_one_lt₀ ha), mul_zero, nonpos_iff_eq_zero] at h
    simp [h, a0]
  calc _ ≤ ((∑' b, x b ^ a * y b ^ (1 - a)) ^ a⁻¹ * (∑' b, y b) ^ (1 - a⁻¹)) ^ a * (∑' b, y b) ^ (1 - a) := by gcongr
    _ = _ := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ a0.le, ENNReal.rpow_inv_rpow a0.ne', ← ENNReal.rpow_mul, mul_assoc,
        ← ENNReal.rpow_add _ _ z hy, show (1 - a⁻¹) * a + (1 - a) = 0 by field_simp; ring, ENNReal.rpow_zero, mul_one]

/-! ## The weighted sum -/
/-- The sum of `p^a p'^(1 - a) w`. It is infinite where `p` has mass off the support of `p'` and `w` is not 0. -/
def renyiWith (a : ℝ) (P P' : PMF β) (w : β → ℝ≥0∞) : ℝ≥0∞ := ∑' b, P b ^ a * P' b ^ (1 - a) * w b
theorem renyi_eq_sum (a : ℝ) (p p' : PMF β) : renyi a p p' = ∑' x, p x ^ a * p' x ^ (1 - a) :=
  tsum_congr fun x => by rw [div_eq_mul_inv, ← ENNReal.rpow_neg, neg_sub]
theorem renyi_eq_with (a : ℝ) (p p' : PMF β) : renyi a p p' = renyiWith a p p' 1 := by
  simp [renyi_eq_sum, renyiWith]
/-- The chain rule. -/
theorem renyiWith_bind (ha : 1 < a) (P P' : PMF β) (K K' : β → PMF γ) (w : γ → ℝ≥0∞) :
    renyiWith a (P.bind K) (P'.bind K') w ≤ renyiWith a P P' fun b => renyiWith a (K b) (K' b) w := by
  unfold renyiWith
  simp only [← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  refine ENNReal.tsum_le_tsum fun c => ?_
  have := subadd ha (fun b => P b * K b c) (fun b => P' b * K' b c) ((P'.bind K').apply_ne_top c)
  rw [PMF.bind_apply, PMF.bind_apply]
  refine (mul_le_mul_left this _).trans (le_of_eq ?_)
  rw [← ENNReal.tsum_mul_right]
  refine tsum_congr fun b => ?_
  rw [ENNReal.mul_rpow_of_ne_top (P.apply_ne_top b) ((K b).apply_ne_top c),
    ENNReal.mul_rpow_of_ne_top (P'.apply_ne_top b) ((K' b).apply_ne_top c)]
  ring
theorem renyiWith_self (ha : 1 < a) (P : PMF β) (w : β → ℝ≥0∞) : renyiWith a P P w = mean P w :=
  tsum_congr fun b => by rw [split_rpow (P.apply_ne_top b) (by linarith)]
theorem renyiWith_const (a : ℝ) (P P' : PMF β) (c : ℝ≥0∞) : renyiWith a P P' (fun _ => c) = renyi a P P' * c := by
  simp only [renyiWith, renyi_eq_sum, ENNReal.tsum_mul_right]
theorem renyiWith_mono_on (ha : 1 < a) (P P' : PMF β) {w w' : β → ℝ≥0∞} (h : ∀ b ∈ P.support, w b ≤ w' b) :
    renyiWith a P P' w ≤ renyiWith a P P' w' := ENNReal.tsum_le_tsum fun b => by
  by_cases z : P b = 0
  · simp [z, show 0 < a by linarith]
  · exact mul_le_mul_right (h b z) _

/-! ## The divergence -/
@[simp] theorem renyi_self (ha : 1 < a) (p : PMF β) : renyi a p p = 1 := by
  rw [renyi_eq_with, renyiWith_self ha]; exact mean_const p 1
theorem one_le_renyi (ha : 1 < a) (p p' : PMF β) : 1 ≤ renyi a p p' := by
  simpa [renyi_eq_sum, p.tsum_coe, p'.tsum_coe] using subadd ha p p' (by simp [p'.tsum_coe])
/-- Two steps multiply. -/
theorem renyi_bind_le_mul (ha : 1 < a) (p p' : PMF β) {f f' : β → PMF γ} {r : ℝ≥0∞}
    (h : ∀ b ∈ p.support, renyi a (f b) (f' b) ≤ r) : renyi a (p.bind f) (p'.bind f') ≤ renyi a p p' * r := by
  rw [renyi_eq_with, ← renyiWith_const]
  exact (renyiWith_bind ha ..).trans (renyiWith_mono_on ha _ _ fun b hb => renyi_eq_with a _ _ ▸ h b hb)
/-- Data processing. -/
theorem renyi_bind_left (ha : 1 < a) (p p' : PMF β) (f : β → PMF γ) : renyi a (p.bind f) (p'.bind f) ≤ renyi a p p' := by
  simpa using renyi_bind_le_mul ha p p' (f := f) (f' := f) (r := 1) fun _ _ => (renyi_self ha _).le
theorem renyi_map (ha : 1 < a) (p p' : PMF β) (f : β → γ) : renyi a (p.map f) (p'.map f) ≤ renyi a p p' :=
  renyi_bind_left ha p p' _
theorem renyi_bind_right_mean (ha : 1 < a) (p : PMF β) (f f' : β → PMF γ) :
    renyi a (p.bind f) (p.bind f') ≤ mean p fun b => renyi a (f b) (f' b) := by
  simp only [renyi_eq_with, ← renyiWith_self ha]; exact renyiWith_bind ha ..
theorem renyi_bind_right (ha : 1 < a) (p : PMF β) {f f' : β → PMF γ} {r : ℝ≥0∞}
    (h : ∀ b ∈ p.support, renyi a (f b) (f' b) ≤ r) : renyi a (p.bind f) (p.bind f') ≤ r := by
  simpa [renyi_self ha] using renyi_bind_le_mul ha p p h
theorem renyi_each (ha : 1 < a) : ∀ (n : ℕ) (p p' : Fin n → PMF β),
    renyi a (each n p) (each n p') ≤ ∏ i, renyi a (p i) (p' i)
  | 0, p, p' => by simp [each, renyi_self ha]
  | n + 1, p, p' => by
    rw [each_cons, each_cons, Fin.prod_univ_succ]
    exact renyi_bind_le_mul ha _ _ fun b _ => (renyi_map ha ..).trans (renyi_each ha n _ _)
theorem renyi_each_pow (ha : 1 < a) (n : ℕ) {p p' : Fin n → PMF β} {r : ℝ≥0∞} (h : ∀ i, renyi a (p i) (p' i) ≤ r) :
    renyi a (each n p) (each n p') ≤ r ^ n :=
  (renyi_each ha n p p').trans (by simpa using prod_le_prod' (s := univ) fun i _ => h i)
theorem renyi_indep₂ (ha : 1 < a) {p1 p1' : Fin (5 * 256) → PMF ℤ} {p2 p2' : Fin (6 * 256) → PMF ℤ} {r r' : ℝ≥0∞}
    (h1 : ∀ i, renyi a (p1 i) (p1' i) ≤ r) (h2 : ∀ i, renyi a (p2 i) (p2' i) ≤ r') :
    renyi a (indep₂ p1 p2) (indep₂ p1' p2') ≤ r ^ 1280 * r' ^ 1536 :=
  (renyi_bind_le_mul ha _ _ fun _ _ => (renyi_map ha ..).trans (renyi_each_pow ha _ h2)).trans
    (mul_le_mul_left (renyi_each_pow ha _ h1) _)
/-- Order infinity bounds each finite order. -/
theorem RatioLe.renyi_le (ha : 1 < a) {k : ℝ≥0∞} {p p' : PMF β} (h : RatioLe k p p') : renyi a p p' ≤ k ^ (a - 1) := by
  rw [renyi, ← mul_one (k ^ _), ← p.tsum_coe, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun x => ?_
  by_cases z : p x = 0
  · simp [z, show 0 < a by linarith]
  have z' : p' x ≠ 0 := h.support_subset z
  refine ENNReal.div_le_of_le_mul ?_
  calc p x ^ a = p x ^ (a - 1) * p x := by
        conv_rhs => rw [← ENNReal.rpow_one (p x), ← ENNReal.rpow_mul, ← ENNReal.rpow_add _ _ z (p.apply_ne_top x)]
        congr 1; ring
    _ ≤ (k * p' x) ^ (a - 1) * p x := mul_le_mul_left (ENNReal.rpow_le_rpow (h x) (by linarith)) _
    _ = _ := by rw [ENNReal.mul_rpow_of_nonneg _ _ (by linarith)]; ring
theorem support_subset_of_renyi (ha : 1 < a) {p p' : PMF β} (h : renyi a p p' ≠ ⊤) : p.support ⊆ p'.support := by
  intro x hx z
  refine h (top_le_iff.1 (le_trans (le_of_eq ?_) (ENNReal.le_tsum x)))
  rw [z, ENNReal.zero_rpow_of_pos (by linarith), ENNReal.div_zero]
  simp [show p x ≠ 0 from hx, p.apply_ne_top x]

/-! ## Probability preservation -/
/-- A mean of a function into `[0, 1]` under `p` is at most `R^(1/a)` times the mean under `p'` to the power `1 - 1/a`,
for `R = renyi a p p'` finite. -/
theorem mean_le_renyi (ha : 1 < a) {p p' : PMF β} (hR : renyi a p p' ≠ ⊤) {φ : β → ℝ≥0∞} (hφ : ∀ b, φ b ≤ 1) :
    mean p φ ≤ renyi a p p' ^ a⁻¹ * mean p' φ ^ (1 - a⁻¹) := by
  have a0 : 0 < a := by linarith
  have i1 : a⁻¹ < 1 := inv_lt_one_of_one_lt₀ ha
  have i0 : 0 < a⁻¹ := inv_pos.2 a0
  have sub := support_subset_of_renyi ha hR
  have H := holder (fun b => p b ^ a * p' b ^ (1 - a) * φ b) (fun b => p' b * φ b) i0 i1
  refine le_trans (ENNReal.tsum_le_tsum fun b => ?_) (H.trans ?_)
  · by_cases z : p b = 0
    · simp [z]
    have z' : p' b ≠ 0 := sub z
    rcases root_term ha (p b) (p'.apply_ne_top b) with e | ⟨e, -⟩
    · calc p b * φ b ≤ (p b ^ a * p' b ^ (1 - a)) ^ a⁻¹ * p' b ^ (1 - a⁻¹) * (φ b ^ a⁻¹ * φ b ^ (1 - a⁻¹)) := by
            gcongr; rw [split_rpow (ne_top_of_le_ne_top ENNReal.one_ne_top (hφ b)) i0]
        _ = _ := by
            rw [ENNReal.mul_rpow_of_nonneg (p b ^ a * p' b ^ (1 - a)) (φ b) i0.le,
              ENNReal.mul_rpow_of_nonneg (p' b) (φ b) (by linarith)]; ring
    · exact absurd e z'
  · gcongr
    · rw [renyi_eq_sum]
      exact ENNReal.tsum_le_tsum fun b => mul_le_of_le_one_right' (hφ b)
    · exact le_of_eq rfl
theorem event_le_renyi (ha : 1 < a) {p p' : PMF β} (hR : renyi a p p' ≠ ⊤) (E : Set β) :
    p.toOuterMeasure E ≤ renyi a p p' ^ a⁻¹ * p'.toOuterMeasure E ^ (1 - a⁻¹) := by
  rw [← mean_ind_set, ← mean_ind_set]; exact mean_le_renyi ha hR fun _ => ind_le_one _
/-- The same raised to the power `a`. -/
theorem event_rpow_le_renyi (ha : 1 < a) {p p' : PMF β} (hR : renyi a p p' ≠ ⊤) (E : Set β) :
    p.toOuterMeasure E ^ a ≤ renyi a p p' * p'.toOuterMeasure E ^ (a - 1) := by
  have a0 : 0 < a := by linarith
  refine (ENNReal.rpow_le_rpow (event_le_renyi ha hR E) a0.le).trans (le_of_eq ?_)
  rw [ENNReal.mul_rpow_of_nonneg _ _ a0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, inv_mul_cancel₀ a0.ne',
    ENNReal.rpow_one, show (1 - a⁻¹) * a = a - 1 by field_simp]
theorem toReal_apply_le_renyi (ha : 1 < a) {p p' : PMF β} {r : ℝ} (r0 : 0 ≤ r) (hR : renyi a p p' ≤ .ofReal r) (x : β) :
    (p x).toReal ≤ r ^ (1 / a) * (p' x).toReal ^ (1 - 1 / a) := by
  have a0 : 0 < a := by linarith
  have i1 := inv_lt_one_of_one_lt₀ ha
  have l := event_le_renyi ha (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hR) {x}
  simp only [PMF.toOuterMeasure_apply_singleton] at l
  have l2 := l.trans (mul_le_mul' (ENNReal.rpow_le_rpow hR (inv_pos.2 a0).le) le_rfl)
  have t : ENNReal.ofReal r ^ a⁻¹ * p' x ^ (1 - a⁻¹) ≠ ⊤ := ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (inv_pos.2 a0).le ENNReal.ofReal_ne_top)
    (ENNReal.rpow_ne_top_of_nonneg (by linarith) (p'.apply_ne_top x))
  refine (ENNReal.toReal_mono t l2).trans (le_of_eq ?_)
  rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal r0, one_div]
end Common
