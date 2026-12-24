import Moulin.Proof.Renyi.AdSpec

open MeasureTheory ProbabilityTheory Matrix Finset
open scoped ENNReal

namespace Moulin.Proof.Renyi.Ad.XL

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {ι : Type} [Fintype ι] [DecidableEq ι] {J : Type} [Fintype J] [DecidableEq J] {V : Type}
variable {Ξ : Type} [Fintype Ξ] {Y : Layout ι J}

section Src

variable (S : Src Ξ ι)

lemma ex_add (f g : (ι → ℝ) → ℝ) : S.Ex (fun x => f x + g x) = S.Ex f + S.Ex g := by
  simp only [Src.Ex, mul_add, sum_add_distrib]

lemma ex_sub (f g : (ι → ℝ) → ℝ) : S.Ex (fun x => f x - g x) = S.Ex f - S.Ex g := by
  simp only [Src.Ex, mul_sub, sum_sub_distrib]

lemma ex_mul (c : ℝ) (f : (ι → ℝ) → ℝ) : S.Ex (fun x => c * f x) = c * S.Ex f := by
  simp only [Src.Ex, mul_sum]
  exact sum_congr rfl fun ξ _ => by ring

lemma ex_const (c : ℝ) : S.Ex (fun _ => c) = c := by
  simp only [Src.Ex, ← sum_mul, S.sum_w, one_mul]

lemma ex_mono {f g : (ι → ℝ) → ℝ} (h : ∀ x, f x ≤ g x) : S.Ex f ≤ S.Ex g :=
  sum_le_sum fun ξ _ => mul_le_mul_of_nonneg_left (h _) (S.w_nonneg ξ)

lemma ex_nonneg {f : (ι → ℝ) → ℝ} (h : ∀ x, 0 ≤ f x) : 0 ≤ S.Ex f :=
  sum_nonneg fun ξ _ => mul_nonneg (S.w_nonneg ξ) (h _)

lemma ex_pos {f : (ι → ℝ) → ℝ} (h : ∀ x, 0 < f x) : 0 < S.Ex f := by
  obtain ⟨ξ, -, hξ⟩ : ∃ ξ ∈ (univ : Finset Ξ), 0 < S.w ξ := by
    by_contra hc
    push_neg at hc
    have := sum_nonpos hc
    rw [S.sum_w] at this
    linarith
  exact sum_pos' (fun ξ _ => mul_nonneg (S.w_nonneg ξ) (h _).le) ⟨ξ, mem_univ _, mul_pos hξ (h _)⟩

lemma ex_congr {f g : (ι → ℝ) → ℝ} (h : ∀ x, f x = g x) : S.Ex f = S.Ex g := by
  simp only [Src.Ex, h]

lemma ex_meas {f : (ι → ℝ) → (ι → ℝ) → ℝ} (h : ∀ x, Measurable fun y => f y x) :
    Measurable fun y => S.Ex (f y) :=
  Finset.measurable_sum _ fun ξ _ => (h _).const_mul _

lemma ex_integrable {α : Type} [MeasurableSpace α] {μ : Measure α} {f : α → (ι → ℝ) → ℝ}
    (h : ∀ x, Integrable (fun t => f t x) μ) : Integrable (fun t => S.Ex (f t)) μ :=
  integrable_finsetSum _ fun ξ _ => (h _).const_mul _

lemma ex_integral {α : Type} [MeasurableSpace α] {μ : Measure α} {f : α → (ι → ℝ) → ℝ}
    (h : ∀ x, Integrable (fun t => f t x) μ) :
    ∫ t, S.Ex (f t) ∂μ = S.Ex fun x => ∫ t, f t x ∂μ := by
  simp only [Src.Ex]
  rw [integral_finsetSum _ fun ξ _ => (h _).const_mul _]
  exact sum_congr rfl fun ξ _ => integral_const_mul _ _

lemma ex_cs {a b : (ι → ℝ) → ℝ} (hb : ∀ x, 0 < b x) :
    (S.Ex a - S.Ex b) ^ 2 ≤ S.Ex b * S.Ex (fun x => (a x - b x) ^ 2 / b x) := by
  rw [← ex_sub]
  unfold Src.Ex
  refine sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun ξ _ => mul_nonneg (S.w_nonneg ξ) (hb _).le)
    (fun ξ _ => mul_nonneg (S.w_nonneg ξ) (div_nonneg (sq_nonneg _) (hb _).le)) fun ξ _ => ?_
  have h0 := hb (S.x ξ)
  apply le_of_eq
  field_simp
  try ring

end Src

noncomputable def alR (ρ Smax cap ρ0 : ℝ) (A : Acts Y V) : J → V → (ι → ℝ) → ℝ :=
  fun j b x => aI ρ A j b x + eA ρ Smax cap ρ0 A j b x
noncomputable def beR (ρ Smax cap gb ρ0 : ℝ) (A : Acts Y V) : J → V → (ι → ℝ) → ℝ :=
  fun j b x => bI ρ Smax gb A j b x + eR ρ Smax cap ρ0 A j b x

lemma RR_eq (S : Src Ξ ι) (ρ Smax cap gb ρ0 : ℝ) (A : Acts Y V) :
    RR S ρ Smax cap gb ρ0 A = Dens S ρ A (alR ρ Smax cap ρ0 A) (beR ρ Smax cap gb ρ0 A) := rfl

noncomputable def cc (A : Acts Y V) (Smax : ℝ) (j : J) (b : V) : ℝ := A.g j b * Real.exp Smax
noncomputable def mm (ρ Smax : ℝ) (A : Acts Y V) (j : J) (b : V) (x : ι → ℝ) : ℝ :=
  min (aI ρ A j b x) (cc A Smax j b)

structure IdealW (ρ Smax gb : ℝ) (A : Acts Y V) : Prop where
  sum : ∀ j b x, aI ρ A j b x + bI ρ Smax gb A j b x = 1 + gb * sm ρ (psi1 Smax (A.vt ρ j b)) x
  psi : ∀ j b x, max (Real.exp (A.S ρ j b x) - Real.exp Smax) 0 ≤ sm ρ (psi1 Smax (A.vt ρ j b)) x

section W

variable {ρ bb Smax cap gb cb ρ0 : ℝ} {A : Acts Y V}

lemma aI_eq (j : J) (b : V) (x : ι → ℝ) : aI ρ A j b x = A.g j b * Real.exp (A.S ρ j b x) := rfl

lemma aI_pos (hG : Gate ρ bb Smax cap gb cb ρ0 A) (j : J) (b : V) (x : ι → ℝ) :
    0 < aI ρ A j b x :=
  mul_pos (hG.g_pos j b) (Real.exp_pos _)

lemma cc_pos (hG : Gate ρ bb Smax cap gb cb ρ0 A) (j : J) (b : V) : 0 < cc A Smax j b :=
  mul_pos (hG.g_pos j b) (Real.exp_pos _)

lemma gb_ge (hG : Gate ρ bb Smax cap gb cb ρ0 A) (j : J) (b : V) : 0 < gb :=
  (hG.g_pos j b).trans_le (hG.g_le j b)

lemma psi_nn (hW : IdealW ρ Smax gb A) (j : J) (b : V) (x : ι → ℝ) :
    0 ≤ sm ρ (psi1 Smax (A.vt ρ j b)) x := (le_max_right _ _).trans (hW.psi j b x)

lemma mm_win (hG : Gate ρ bb Smax cap gb cb ρ0 A) (j : J) (b : V) (x : ι → ℝ)
    (h : A.S ρ j b x ≤ Smax) : mm ρ Smax A j b x = aI ρ A j b x :=
  min_eq_left (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 h) (hG.g_pos j b).le)

lemma mm_above (hG : Gate ρ bb Smax cap gb cb ρ0 A) (j : J) (b : V) (x : ι → ℝ)
    (h : Smax < A.S ρ j b x) : mm ρ Smax A j b x = cc A Smax j b :=
  min_eq_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 h.le) (hG.g_pos j b).le)

lemma mm_pos (hG : Gate ρ bb Smax cap gb cb ρ0 A) (j : J) (b : V) (x : ι → ℝ) :
    0 < mm ρ Smax A j b x := lt_min (aI_pos hG j b x) (cc_pos hG j b)

lemma mm_le_cb (hG : Gate ρ bb Smax cap gb cb ρ0 A) (j : J) (b : V) (x : ι → ℝ) :
    mm ρ Smax A j b x ≤ cb := (min_le_right _ _).trans (hG.c_le j b)

lemma bI_ge (hG : Gate ρ bb Smax cap gb cb ρ0 A) (hW : IdealW ρ Smax gb A) (j : J) (b : V)
    (x : ι → ℝ) : 1 - mm ρ Smax A j b x ≤ bI ρ Smax gb A j b x := by
  have hs := hW.sum j b x
  have hp := psi_nn hW j b x
  have hgb := gb_ge hG j b
  by_cases h : A.S ρ j b x ≤ Smax
  · rw [mm_win hG j b x h]
    nlinarith
  · push_neg at h
    rw [mm_above hG j b x h]
    have h1 : Real.exp Smax < Real.exp (A.S ρ j b x) := Real.exp_lt_exp.2 h
    have h2 := hW.psi j b x
    rw [max_eq_left (by linarith)] at h2
    have h3 : A.g j b * (Real.exp (A.S ρ j b x) - Real.exp Smax) ≤
        gb * sm ρ (psi1 Smax (A.vt ρ j b)) x :=
      le_trans (mul_le_mul_of_nonneg_right (hG.g_le j b) (by linarith))
        (mul_le_mul_of_nonneg_left h2 hgb.le)
    rw [aI_eq] at hs
    unfold cc
    nlinarith

lemma bI_pos (hG : Gate ρ bb Smax cap gb cb ρ0 A) (hW : IdealW ρ Smax gb A) (hcb : cb < 1)
    (j : J) (b : V) (x : ι → ℝ) : 0 < bI ρ Smax gb A j b x := by
  have := bI_ge hG hW j b x
  have := mm_le_cb hG j b x
  linarith

lemma one_le_sum (hG : Gate ρ bb Smax cap gb cb ρ0 A) (hW : IdealW ρ Smax gb A) (j : J) (b : V)
    (x : ι → ℝ) : 1 ≤ aI ρ A j b x + bI ρ Smax gb A j b x := by
  rw [hW.sum j b x]
  have := psi_nn hW j b x
  have := gb_ge hG j b
  nlinarith

lemma eA_abs (hG : Gate ρ bb Smax cap gb cb ρ0 A) (hρ0 : 0 ≤ ρ0) (j : J) (b : V) (x : ι → ℝ) :
    |eA ρ Smax cap ρ0 A j b x| ≤ ρ0 * aI ρ A j b x := by
  have ha := aI_pos hG j b x
  unfold eA
  split_ifs with h1 h2
  · exact hG.window j b x h1 h2
  · rw [abs_of_nonneg (mul_nonneg hρ0 ha.le)]
  · simp only [abs_zero]; positivity

lemma eR_abs (hG : Gate ρ bb Smax cap gb cb ρ0 A) (hρ0 : 0 ≤ ρ0) (j : J) (b : V) (x : ι → ℝ) :
    |eR ρ Smax cap ρ0 A j b x| ≤ ρ0 * mm ρ Smax A j b x := by
  have hm := mm_pos hG j b x
  unfold eR
  split_ifs with h1 h2
  · rw [mm_win hG j b x h2, abs_sub_comm]
    exact hG.window j b x h1 h2
  · rw [mm_above hG j b x (not_le.1 h2)]
    unfold cc
    exact (abs_of_nonneg (mul_nonneg hρ0 (mul_pos (hG.g_pos j b) (Real.exp_pos _)).le)).le
  · simp only [abs_zero]; positivity

lemma eAR_nn (hG : Gate ρ bb Smax cap gb cb ρ0 A) (hρ0 : 0 ≤ ρ0) (j : J) (b : V) (x : ι → ℝ) :
    0 ≤ eA ρ Smax cap ρ0 A j b x + eR ρ Smax cap ρ0 A j b x := by
  have ha := aI_pos hG j b x
  have hc := cc_pos hG j b
  unfold eA eR cc at *
  split_ifs <;> nlinarith

lemma eAR_le (hG : Gate ρ bb Smax cap gb cb ρ0 A) (hρ0 : 0 ≤ ρ0) (j : J) (b : V) (x : ι → ℝ) :
    eA ρ Smax cap ρ0 A j b x + eR ρ Smax cap ρ0 A j b x ≤
      if Smax < A.S ρ j b x then ρ0 * (aI ρ A j b x + A.g j b * Real.exp Smax) else 0 := by
  have ha := aI_pos hG j b x
  have hc := cc_pos hG j b
  unfold eA eR cc at *
  split_ifs <;> first | linarith | nlinarith

lemma good_acc (hG : Gate ρ bb Smax cap gb cb ρ0 A) (j : J) (b : V) (x : ι → ℝ)
    (hc : |A.S ρ j b x| ≤ cap) : A.p j b x ≤ aI ρ A j b x + eA ρ Smax cap ρ0 A j b x := by
  unfold eA
  rw [if_pos hc]
  split_ifs with h2
  · linarith
  · have := hG.above_le j b x hc (not_le.1 h2)
    rw [aI_eq]; linarith

lemma good_rej (hG : Gate ρ bb Smax cap gb cb ρ0 A) (hW : IdealW ρ Smax gb A) (j : J) (b : V)
    (x : ι → ℝ) (hc : |A.S ρ j b x| ≤ cap) :
    1 - A.p j b x ≤ bI ρ Smax gb A j b x + eR ρ Smax cap ρ0 A j b x := by
  unfold eR
  rw [if_pos hc]
  split_ifs with h2
  · have := one_le_sum hG hW j b x
    linarith
  · have hab := hG.above_ge j b x hc (not_le.1 h2)
    have hs := hW.sum j b x
    have h1 : Real.exp Smax < Real.exp (A.S ρ j b x) := Real.exp_lt_exp.2 (not_le.1 h2)
    have h3 := hW.psi j b x
    rw [max_eq_left (by linarith)] at h3
    have hgb := gb_ge hG j b
    have h4 : gb * (Real.exp (A.S ρ j b x) - Real.exp Smax) ≤ gb * sm ρ (psi1 Smax (A.vt ρ j b)) x :=
      mul_le_mul_of_nonneg_left h3 hgb.le
    rw [aI_eq] at hs
    linarith

lemma exc_le (hG : Gate ρ bb Smax cap gb cb ρ0 A) (hW : IdealW ρ Smax gb A) (hρ0 : 0 ≤ ρ0)
    (j : J) (b : V) (x : ι → ℝ) :
    alR ρ Smax cap ρ0 A j b x + beR ρ Smax cap gb ρ0 A j b x - 1 ≤
      gb * sm ρ (psi1 Smax (A.vt ρ j b)) x +
        (if Smax < A.S ρ j b x then ρ0 * (aI ρ A j b x + A.g j b * Real.exp Smax) else 0) := by
  have := eAR_le hG hρ0 j b x
  have := hW.sum j b x
  unfold alR beR
  linarith

lemma kap_le (hG : Gate ρ bb Smax cap gb cb ρ0 A) (hW : IdealW ρ Smax gb A) (hρ0 : 0 ≤ ρ0)
    (hcb : cb < 1) (j : J) (b : V) (x : ι → ℝ) :
    eA ρ Smax cap ρ0 A j b x ^ 2 / aI ρ A j b x + eR ρ Smax cap ρ0 A j b x ^ 2 / bI ρ Smax gb A j b x ≤
      ρ0 ^ 2 * (aI ρ A j b x + mm ρ Smax A j b x ^ 2 / (1 - mm ρ Smax A j b x)) := by
  have ha := aI_pos hG j b x
  have hm := mm_pos hG j b x
  have hmc := mm_le_cb hG j b x
  have hb := bI_ge hG hW j b x
  have h1m : 0 < 1 - mm ρ Smax A j b x := by linarith
  have e1 : eA ρ Smax cap ρ0 A j b x ^ 2 ≤ (ρ0 * aI ρ A j b x) ^ 2 := by
    have := eA_abs hG hρ0 j b x
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) this 2
  have e2 : eR ρ Smax cap ρ0 A j b x ^ 2 ≤ (ρ0 * mm ρ Smax A j b x) ^ 2 := by
    have := eR_abs hG hρ0 j b x
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) this 2
  have t1 : eA ρ Smax cap ρ0 A j b x ^ 2 / aI ρ A j b x ≤ ρ0 ^ 2 * aI ρ A j b x := by
    rw [div_le_iff₀ ha]; nlinarith
  have t2 : eR ρ Smax cap ρ0 A j b x ^ 2 / bI ρ Smax gb A j b x ≤
      ρ0 ^ 2 * (mm ρ Smax A j b x ^ 2 / (1 - mm ρ Smax A j b x)) := by
    calc _ ≤ (ρ0 * mm ρ Smax A j b x) ^ 2 / bI ρ Smax gb A j b x :=
          div_le_div_of_nonneg_right e2 (by linarith)
      _ ≤ (ρ0 * mm ρ Smax A j b x) ^ 2 / (1 - mm ρ Smax A j b x) :=
          div_le_div_of_nonneg_left (sq_nonneg _) h1m hb
      _ = _ := by ring
  nlinarith

lemma relA (hG : Gate ρ bb Smax cap gb cb ρ0 A) (hρ0 : 0 ≤ ρ0) {η1 : ℝ} (h : ρ0 ≤ η1) (j : J) (b : V)
    (x : ι → ℝ) : |eA ρ Smax cap ρ0 A j b x| ≤ η1 * aI ρ A j b x :=
  (eA_abs hG hρ0 j b x).trans (mul_le_mul_of_nonneg_right h (aI_pos hG j b x).le)

lemma relR (hG : Gate ρ bb Smax cap gb cb ρ0 A) (hW : IdealW ρ Smax gb A) (hρ0 : 0 ≤ ρ0)
    {η1 : ℝ} (hη1 : 0 ≤ η1) (h : ρ0 * cb ≤ η1 * (1 - cb)) (j : J) (b : V) (x : ι → ℝ) :
    |eR ρ Smax cap ρ0 A j b x| ≤ η1 * bI ρ Smax gb A j b x := by
  have h1 := eR_abs hG hρ0 j b x
  have h2 := mm_le_cb hG j b x
  have h3 := bI_ge hG hW j b x
  calc _ ≤ ρ0 * mm ρ Smax A j b x := h1
    _ ≤ ρ0 * cb := mul_le_mul_of_nonneg_left h2 hρ0
    _ ≤ η1 * (1 - cb) := h
    _ ≤ η1 * bI ρ Smax gb A j b x := mul_le_mul_of_nonneg_left (by linarith) hη1

end W

lemma rho_alg {ai bi e e' Δ η K E : ℝ} (hai : 0 < ai) (hbi : 0 < bi) (hΔ : |Δ| ≤ η) (hη1 : η ≤ 1)
    (hee : 0 ≤ e + e') (hm0 : 1 ≤ ai + bi) (hE : ai + bi - 1 + (e + e') ≤ E)
    (hK : e ^ 2 / ai + e' ^ 2 / bi ≤ K) :
    ((1 + Δ) * (ai + e) - ai) ^ 2 / ai + ((1 + Δ) * (bi + e') - bi) ^ 2 / bi ≤
      Δ ^ 2 + (1 + η) ^ 2 * K + 4 * η * E := by
  have hη0 : 0 ≤ η := (abs_nonneg _).trans hΔ
  have hΔ1 := abs_le.1 hΔ
  have ex : ((1 + Δ) * (ai + e) - ai) ^ 2 / ai + ((1 + Δ) * (bi + e') - bi) ^ 2 / bi =
      Δ ^ 2 * (ai + bi) + 2 * Δ * (1 + Δ) * (e + e') + (1 + Δ) ^ 2 * (e ^ 2 / ai + e' ^ 2 / bi) := by
    field_simp; ring
  rw [ex]
  have hk0 : 0 ≤ e ^ 2 / ai + e' ^ 2 / bi := by positivity
  have hEe : e + e' ≤ E := by linarith
  have hE0 : 0 ≤ E := by linarith
  have hD2 : Δ ^ 2 ≤ η ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hΔ 2
  have h1 : (1 + Δ) ^ 2 ≤ (1 + η) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  have t1 : Δ ^ 2 * (ai + bi) + 2 * Δ ^ 2 * (e + e') ≤ Δ ^ 2 + η ^ 2 * (2 * E) := by
    have : ai + bi - 1 + 2 * (e + e') ≤ 2 * E := by linarith
    have h0 : 0 ≤ ai + bi - 1 + 2 * (e + e') := by linarith
    nlinarith [sq_nonneg Δ]
  have t2 : 2 * Δ * (e + e') ≤ 2 * η * E := by nlinarith
  have t3 : (1 + Δ) ^ 2 * (e ^ 2 / ai + e' ^ 2 / bi) ≤ (1 + η) ^ 2 * K :=
    le_trans (mul_le_mul_of_nonneg_right h1 hk0) (mul_le_mul_of_nonneg_left hK (sq_nonneg _))
  have hηη : η ^ 2 ≤ η := by nlinarith
  have t4 : η ^ 2 * (2 * E) ≤ 2 * η * E := by
    calc η ^ 2 * (2 * E) ≤ η * (2 * E) := mul_le_mul_of_nonneg_right hηη (by linarith)
      _ = 2 * η * E := by ring
  nlinarith

lemma amgm {e N la : ℝ} (he : 0 < e) (hN : 0 ≤ N) (hla : 0 < la) :
    √N ≤ e * N / (2 * la) + la * e⁻¹ / 2 := by
  have hs := Real.sq_sqrt hN
  have key : 0 ≤ (e * √N - la) ^ 2 := sq_nonneg _
  have eq : e * N / (2 * la) + la * e⁻¹ / 2 = (e ^ 2 * N + la ^ 2) / (2 * la * e) := by
    field_simp
    try ring
  rw [eq, le_div_iff₀ (by positivity)]
  nlinarith

lemma abs_le_t (x t : ℝ) (q : ℕ) (ht : 0 < t) (hq : 1 ≤ q) :
    |x| ≤ t + √(x ^ (2 * q)) / t ^ (q - 1) := by
  have hs : √(x ^ (2 * q)) = |x| ^ q := by
    rw [show x ^ (2 * q) = (|x| ^ q) ^ 2 by rw [← abs_pow, sq_abs, ← pow_mul, mul_comm]]
    exact Real.sqrt_sq (pow_nonneg (abs_nonneg _) _)
  rw [hs]
  have htq : 0 < t ^ (q - 1) := pow_pos ht _
  by_cases h : |x| ≤ t
  · have : 0 ≤ |x| ^ q / t ^ (q - 1) := div_nonneg (pow_nonneg (abs_nonneg _) _) htq.le
    linarith
  · push_neg at h
    have h2 : t ^ (q - 1) ≤ |x| ^ (q - 1) := pow_le_pow_left₀ ht.le h.le _
    have h3 : |x| * t ^ (q - 1) ≤ |x| ^ q := by
      calc |x| * t ^ (q - 1) ≤ |x| * |x| ^ (q - 1) := mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
        _ = |x| ^ q := by rw [← pow_succ']; congr 1; omega
    have : |x| ≤ |x| ^ q / t ^ (q - 1) := by rw [le_div_iff₀ htq]; exact h3
    linarith

end Moulin.Proof.Renyi.Ad.XL
