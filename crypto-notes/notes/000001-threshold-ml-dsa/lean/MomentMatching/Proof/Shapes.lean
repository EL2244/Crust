import MomentMatching.Proof.Discrete
import MomentMatching.Proof.Hermite
/-! # Smoothing of Gaussian shapes -/

section
open scoped ENNReal BigOperators Classical Matrix
open MeasureTheory ProbabilityTheory Matrix
namespace MomentMatching.Proof
section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem inv_ge_diag {s : ι → ℝ} (hs : ∀ i, 0 < s i) {P : Matrix ι ι ℝ} (hP : P.PosDef)
    (hle : (diagonal (fun i => 1 / s i ^ 2) - P).PosSemidef) :
    (P⁻¹ - diagonal fun i => s i ^ 2).PosSemidef := by
  have hu : IsUnit P.det := hP.det_pos.ne'.isUnit
  have hH : P.IsHermitian := hP.isHermitian
  have hsym : Pᵀ = P := by simpa using hH.eq
  refine PosSemidef.of_dotProduct_mulVec_nonneg
    ((hH.inv).sub (isHermitian_diagonal_of_self_adjoint _ (by ext i; simp))) fun x => ?_
  simp only [star_trivial]
  set D : Matrix ι ι ℝ := diagonal fun i => 1 / s i ^ 2
  set y : ι → ℝ := fun i => s i ^ 2 * x i
  set a : ι → ℝ := P⁻¹ *ᵥ x
  have hPa : P *ᵥ a = x := by simp only [a, mulVec_mulVec, mul_nonsing_inv _ hu, one_mulVec]
  have hDy : D *ᵥ y = x := by
    funext i; simp only [D, y, mulVec_diagonal]; have := hs i; field_simp
  have hxy : x ⬝ᵥ (diagonal fun i => s i ^ 2) *ᵥ x = x ⬝ᵥ y := by
    congr 1; ext i; rw [mulVec_diagonal]
  have hsymm : ∀ u v : ι → ℝ, u ⬝ᵥ P *ᵥ v = v ⬝ᵥ P *ᵥ u := by
    intro u v
    rw [dotProduct_mulVec, ← mulVec_transpose, hsym, dotProduct_comm]
  have h1 := hP.posSemidef.dotProduct_mulVec_nonneg (a - y)
  have h2 := hle.dotProduct_mulVec_nonneg y
  simp only [star_trivial] at h1 h2
  have e1 : (a - y) ⬝ᵥ P *ᵥ (a - y) = x ⬝ᵥ a - 2 * (x ⬝ᵥ y) + y ⬝ᵥ P *ᵥ y := by
    rw [mulVec_sub, dotProduct_sub, sub_dotProduct, sub_dotProduct, hPa, hsymm a y, hPa]
    rw [dotProduct_comm a x, dotProduct_comm y x]; ring
  have e2 : y ⬝ᵥ (D - P) *ᵥ y = x ⬝ᵥ y - y ⬝ᵥ P *ᵥ y := by
    rw [sub_mulVec, dotProduct_sub, hDy, dotProduct_comm]
  rw [sub_mulVec, dotProduct_sub, hxy]
  have : x ⬝ᵥ P⁻¹ *ᵥ x = x ⬝ᵥ a := rfl
  rw [this]
  linarith

theorem lintegral_pdfM {S : Matrix ι ι ℝ} (hS : S.PosDef) (m : ι → ℝ) :
    ∫⁻ x : ι → ℝ, ENNReal.ofReal (Theta.pdfM S fun i => x i - m i) = 1 := by
  have h := Theta.N_eq_pdf (WithLp.toLp 2 m) hS
  have h1 : (Gauss.N (WithLp.toLp 2 m) S) Set.univ = 1 := measure_univ
  rw [h, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h1
  have hm : Measurable fun x : ι → ℝ => ENNReal.ofReal (Theta.pdfM S fun i => x i - m i) :=
    ENNReal.measurable_ofReal.comp ((Theta.continuous_pdfM S).comp (by fun_prop)).measurable
  rw [← h1, ← (PiLp.volume_preserving_ofLp ι).lintegral_comp hm]
  rfl

end

noncomputable def gshape {ι : Type} [Fintype ι] (P : Matrix ι ι ℝ) (m x : ι → ℝ) : ℝ :=
  Real.exp (-(∑ i, ∑ j, (x i - m i) * P i j * (x j - m j)) / 2)

theorem gshape_eq {ι : Type} [Fintype ι] [DecidableEq ι] {P : Matrix ι ι ℝ} (hP : P.PosDef) (m x : ι → ℝ) :
    gshape P m x = (√(2 * Real.pi) ^ Fintype.card ι * √(P⁻¹).det) * Theta.pdfM P⁻¹ (fun i => x i - m i) := by
  have hu : IsUnit P.det := hP.det_pos.ne'.isUnit
  have hS : (P⁻¹).PosDef := hP.inv
  have hK0 : 0 < √(2 * Real.pi) ^ Fintype.card ι * √(P⁻¹).det := by
    have := hS.det_pos; have := Real.pi_pos; positivity
  have hrho : Theta.rhoM P⁻¹ (fun i => x i - m i) = gshape P m x := by
    unfold Theta.rhoM gshape
    rw [nonsing_inv_nonsing_inv _ hu]
    have e : (fun i => x i - m i) ⬝ᵥ (P *ᵥ fun i => x i - m i) =
        ∑ i, ∑ j, (x i - m i) * P i j * (x j - m j) := by
      simp only [dotProduct, mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [e]
  have hd : 0 < √(P⁻¹).det := Real.sqrt_pos.2 hS.det_pos
  have hp : 0 < √(2 * Real.pi) ^ Fintype.card ι := by have := Real.pi_pos; positivity
  rw [Theta.pdfM, hrho]
  field_simp

theorem gs_core {ι G : Type} [Fintype ι] [DecidableEq ι] [AddCommGroup G] [Fintype G] {Ab : (ι → ℤ) →+ G}
    {s : ι → ℝ} {ε : ℝ} {P : Matrix ι ι ℝ} (m : ι → ℝ) (w : G) (hA : Function.Surjective Ab)
    (hs : ∀ i, 0 < s i) (hε : 0 ≤ ε) (hg : Theta.Good Ab s ε) (hP : P.PosDef)
    (hle : (diagonal (fun i => 1 / s i ^ 2) - P).PosSemidef) :
    (∑' z : ι → ℤ, if Ab z = w then ENNReal.ofReal (gshape P m fun i => z i) else 0) ∈
      Set.Icc (ENNReal.ofReal ((1 - ε) / Fintype.card G) * ∫⁻ x, ENNReal.ofReal (gshape P m x))
        (ENNReal.ofReal ((1 + ε) / Fintype.card G) * ∫⁻ x, ENNReal.ofReal (gshape P m x)) := by
  have hS : (P⁻¹ - diagonal fun i => s i ^ 2).PosSemidef := inv_ge_diag hs hP hle
  have hSpd : (P⁻¹).PosDef := hP.inv
  have hK0 : 0 < √(2 * Real.pi) ^ Fintype.card ι * √(P⁻¹).det := by
    have := hSpd.det_pos; have := Real.pi_pos; positivity
  have hsm := Theta.smooth_coset m hA hs hε hg hS w
  have hint : ∫⁻ x, ENNReal.ofReal (gshape P m x) =
      ENNReal.ofReal (√(2 * Real.pi) ^ Fintype.card ι * √(P⁻¹).det) := by
    simp_rw [gshape_eq hP, ENNReal.ofReal_mul hK0.le]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_pdfM hSpd m, mul_one]
  have hsum : (∑' z : ι → ℤ, if Ab z = w then ENNReal.ofReal (gshape P m fun i => z i) else 0) =
      ENNReal.ofReal (√(2 * Real.pi) ^ Fintype.card ι * √(P⁻¹).det) * ∑' z : ι → ℤ,
        (if Ab z = w then ENNReal.ofReal (Theta.pdfM P⁻¹ fun i => (z i : ℝ) - m i) else 0) := by
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun z => ?_
    split_ifs
    · rw [gshape_eq hP, ENNReal.ofReal_mul hK0.le]
    · simp
  rw [hsum, hint]
  refine ⟨?_, ?_⟩
  · rw [mul_comm]; gcongr; exact hsm.1
  · rw [mul_comm (ENNReal.ofReal ((1 + ε) / _))]; gcongr; exact hsm.2

section
variable {ι J : Type} [Fintype ι] [DecidableEq ι] [Fintype J]
def precOf (u : J → ι → ℝ) : Matrix ι ι ℝ := fun i k => ∑ j, u j i * u j k
def lin (u x : ι → ℝ) : ℝ := ∑ k, u k * x k

noncomputable def ashape (u : J → ι → ℝ) (β : J → ℝ) (x : ι → ℝ) : ℝ :=
  Real.exp (-(∑ j, (lin (u j) x - β j) ^ 2) / 2)

theorem quad_precOf (u : J → ι → ℝ) (y : ι → ℝ) :
    ∑ i, ∑ k, y i * precOf u i k * y k = ∑ j, lin (u j) y ^ 2 := by
  have h : ∀ j, lin (u j) y ^ 2 = ∑ i, ∑ k, u j i * y i * (u j k * y k) := by
    intro j; rw [sq, lin, Finset.sum_mul_sum]
  rw [Finset.sum_congr rfl fun j _ => h j]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [precOf, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem precOf_mulVec (u : J → ι → ℝ) (m : ι → ℝ) (i : ι) :
    (precOf u *ᵥ m) i = ∑ j, lin (u j) m * u j i := by
  simp only [mulVec, dotProduct, precOf, lin, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring

theorem ashape_eq (u : J → ι → ℝ) (β : J → ℝ) {m : ι → ℝ}
    (hm : ∀ i, ∑ j, lin (u j) m * u j i = ∑ j, β j * u j i) (x : ι → ℝ) :
    ashape u β x = Real.exp (-(∑ j, (β j ^ 2 - lin (u j) m ^ 2)) / 2) * gshape (precOf u) m x := by
  unfold ashape gshape
  rw [← Real.exp_add, quad_precOf u (fun i => x i - m i)]
  congr 1
  have hlin : ∀ j, lin (u j) (fun i => x i - m i) = lin (u j) x - lin (u j) m := fun j => by
    simp only [lin, mul_sub, Finset.sum_sub_distrib]
  have hcross : ∑ j, (lin (u j) m - β j) * lin (u j) x = 0 := by
    have : ∀ j, (lin (u j) m - β j) * lin (u j) x = ∑ i, (lin (u j) m * u j i - β j * u j i) * x i := by
      intro j; simp only [lin, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [Finset.sum_congr rfl fun j _ => this j, Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [← Finset.sum_mul, Finset.sum_sub_distrib, hm i, sub_self, zero_mul]
  simp only [hlin]
  have e : ∀ j, (lin (u j) x - β j) ^ 2 = (lin (u j) x - lin (u j) m) ^ 2 + (β j ^ 2 - lin (u j) m ^ 2) +
      2 * ((lin (u j) m - β j) * lin (u j) x) := fun j => by ring
  simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, hcross]
  ring

end

theorem gs_aff {ι G J : Type} [Fintype ι] [DecidableEq ι] [AddCommGroup G] [Fintype G] [Fintype J]
    {Ab : (ι → ℤ) →+ G} {s : ι → ℝ} {ε : ℝ} (u : J → ι → ℝ) (β : J → ℝ) (w : G)
    (hA : Function.Surjective Ab) (hs : ∀ i, 0 < s i) (hε : 0 ≤ ε) (hg : Theta.Good Ab s ε)
    (hP : (precOf u).PosDef) (hle : (diagonal (fun i => 1 / s i ^ 2) - precOf u).PosSemidef) :
    (∑' z : ι → ℤ, if Ab z = w then ENNReal.ofReal (ashape u β fun i => z i) else 0) ∈
      Set.Icc (ENNReal.ofReal ((1 - ε) / Fintype.card G) * ∫⁻ x, ENNReal.ofReal (ashape u β x))
        (ENNReal.ofReal ((1 + ε) / Fintype.card G) * ∫⁻ x, ENNReal.ofReal (ashape u β x)) := by
  have hu : IsUnit (precOf u).det := hP.det_pos.ne'.isUnit
  set m : ι → ℝ := (precOf u)⁻¹ *ᵥ fun i => ∑ j, β j * u j i with hmd
  have hm : ∀ i, ∑ j, lin (u j) m * u j i = ∑ j, β j * u j i := by
    intro i
    rw [← precOf_mulVec, hmd, mulVec_mulVec, mul_nonsing_inv _ hu, one_mulVec]
  have hK := Real.exp_pos (-(∑ j, (β j ^ 2 - lin (u j) m ^ 2)) / 2)
  have hg0 := gs_core m w hA hs hε hg hP hle
  have e1 : (∑' z : ι → ℤ, if Ab z = w then ENNReal.ofReal (ashape u β fun i => z i) else 0) =
      ENNReal.ofReal (Real.exp (-(∑ j, (β j ^ 2 - lin (u j) m ^ 2)) / 2)) * ∑' z : ι → ℤ, if Ab z = w then ENNReal.ofReal (gshape (precOf u) m fun i => z i)
        else 0 := by
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun z => ?_
    split_ifs
    · rw [ashape_eq u β hm, ENNReal.ofReal_mul hK.le]
    · simp
  have e2 : ∫⁻ x, ENNReal.ofReal (ashape u β x) =
      ENNReal.ofReal (Real.exp (-(∑ j, (β j ^ 2 - lin (u j) m ^ 2)) / 2)) * ∫⁻ x, ENNReal.ofReal (gshape (precOf u) m x) := by
    simp_rw [ashape_eq u β hm, ENNReal.ofReal_mul hK.le]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rw [e1, e2]
  refine ⟨?_, ?_⟩
  · rw [mul_left_comm]; gcongr; exact hg0.1
  · rw [mul_left_comm]; gcongr; exact hg0.2

end MomentMatching.Proof
end

section
set_option linter.unusedSectionVars false
open scoped ENNReal BigOperators Classical Matrix NNReal
open MeasureTheory ProbabilityTheory Matrix
namespace MomentMatching.Proof
section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

noncomputable def kS (σ v : ι → ℝ) (B : ℝ) (g : ℝ → ℝ≥0∞) (x : ι → ℝ) : ℝ≥0∞ :=
  ∫⁻ ξ, g (score σ v B x ξ) ∂γ1
noncomputable def tS (σ v : ι → ℝ) (B : ℝ) : ℝ := √(B ^ 2 - nsq σ v) / B
noncomputable def tv (σ v : ι → ℝ) (B : ℝ) : ℝ≥0 := ⟨tS σ v B ^ 2, sq_nonneg _⟩
theorem tv_coe (σ v : ι → ℝ) (B : ℝ) : (tv σ v B : ℝ) = tS σ v B ^ 2 := rfl

theorem tS_pos {σ v : ι → ℝ} {B : ℝ} (hB : 0 < B) (hb : nsq σ v < B ^ 2) : 0 < tS σ v B :=
  div_pos (Real.sqrt_pos.2 (by linarith)) hB

theorem score_eq (σ v : ι → ℝ) {B : ℝ} (hB : B ≠ 0) (x : ι → ℝ) (ξ : ℝ) :
    score σ v B x ξ = ipS σ x v / B + tS σ v B * ξ := by
  unfold score tS; field_simp

theorem kS_theta {σ v : ι → ℝ} {B : ℝ} (hB : 0 < B) (hb : nsq σ v < B ^ 2) {g : ℝ → ℝ≥0∞}
    (hg : Measurable g) (x : ι → ℝ) :
    kS σ v B g x = ∫⁻ θ, ENNReal.ofReal (gaussianPDFReal (ipS σ x v / B) (tv σ v B) θ) * g θ := by
  have ht := tS_pos hB hb
  have htv : tv σ v B ≠ 0 := by
    intro h
    have h' : tS σ v B ^ 2 = 0 := congrArg (fun r : ℝ≥0 => (r : ℝ)) h
    exact absurd h' (by positivity)
  have hmap : γ1.map (fun ξ => ipS σ x v / B + tS σ v B * ξ) = gaussianReal (ipS σ x v / B) (tv σ v B) := by
    have h1 := gaussianReal_map_const_mul (μ := 0) (v := 1) (tS σ v B)
    have e : (fun ξ => ipS σ x v / B + tS σ v B * ξ) = (fun y => ipS σ x v / B + y) ∘ fun ξ => tS σ v B * ξ := rfl
    rw [e, ← Measure.map_map (by fun_prop) (by fun_prop), h1, gaussianReal_map_const_add]
    congr 1
    · ring
    · ext; simp only [NNReal.coe_mul, NNReal.coe_one, mul_one]; rfl
  unfold kS
  simp_rw [score_eq σ v hB.ne']
  rw [← lintegral_map hg (by fun_prop), hmap, gaussianReal_of_var_ne_zero _ htv,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _) hg]
  rfl

noncomputable def uS (σ v : ι → ℝ) (B : ℝ) : Option ι → ι → ℝ
  | none => fun k => v k / (σ k ^ 2 * B * tS σ v B)
  | some j => fun k => if k = j then 1 / σ j else 0

noncomputable def βS (σ v : ι → ℝ) (B θ : ℝ) : Option ι → ℝ
  | none => θ / tS σ v B
  | some _ => 0

noncomputable def cS (σ v : ι → ℝ) (B : ℝ) : ℝ :=
  (∏ k, (σ k * √(2 * Real.pi))⁻¹) * (√(2 * Real.pi * tS σ v B ^ 2))⁻¹

theorem cS_pos {σ v : ι → ℝ} {B : ℝ} (hσ : ∀ k, 0 < σ k) (hB : 0 < B) (hb : nsq σ v < B ^ 2) :
    0 < cS σ v B := by
  have := tS_pos hB hb; have := Real.pi_pos
  refine mul_pos (Finset.prod_pos fun k _ => ?_) ?_
  · have := hσ k; positivity
  · positivity

theorem lin_uS_none (σ v : ι → ℝ) (B : ℝ) (y : ι → ℝ) :
    lin (uS σ v B none) y = ipS σ y v / (B * tS σ v B) := by
  simp only [lin, uS, ipS, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases h : σ k ^ 2 * B * tS σ v B = 0
  · rw [h, div_zero, zero_mul]
    rcases mul_eq_zero.1 h with h' | h'
    · rcases mul_eq_zero.1 h' with h'' | h''
      · rw [h'', div_zero, zero_div]
      · rw [h'', zero_mul, div_zero]
    · rw [h', mul_zero, div_zero]
  · field_simp

theorem lin_uS_some (σ v : ι → ℝ) (B : ℝ) (j : ι) (y : ι → ℝ) : lin (uS σ v B (some j)) y = y j / σ j := by
  simp only [lin, uS, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  ring

theorem sum_lin_uS (σ v : ι → ℝ) (B : ℝ) (y : ι → ℝ) :
    ∑ j, lin (uS σ v B j) y ^ 2 = (ipS σ y v / (B * tS σ v B)) ^ 2 + nsq σ y := by
  rw [Fintype.sum_option, lin_uS_none]
  simp only [lin_uS_some, nsq]

theorem shape_eq {σ v : ι → ℝ} {B : ℝ} (hB : 0 < B) (hb : nsq σ v < B ^ 2) (x : ι → ℝ) (θ : ℝ) :
    Discrete.Nd σ x * gaussianPDFReal (ipS σ x v / B) (tv σ v B) θ = cS σ v B * ashape (uS σ v B) (βS σ v B θ) x := by
  have ht := tS_pos hB hb
  have e2 : -((ipS σ x v / (B * tS σ v B) - θ / tS σ v B) ^ 2 + nsq σ x) / 2 =
      -nsq σ x / 2 + -(θ - ipS σ x v / B) ^ 2 / (2 * tS σ v B ^ 2) := by
    field_simp; ring
  have hsum : ∑ j, (lin (uS σ v B j) x - βS σ v B θ j) ^ 2 =
      (ipS σ x v / (B * tS σ v B) - θ / tS σ v B) ^ 2 + nsq σ x := by
    rw [Fintype.sum_option]; simp only [βS, lin_uS_none, lin_uS_some, sub_zero]; rfl
  unfold ashape
  rw [hsum, e2, Real.exp_add]
  unfold Discrete.Nd rho gaussianPDFReal cS
  rw [tv_coe]
  ring

noncomputable def fS (σ v : ι → ℝ) (B : ℝ) (g : ℝ → ℝ≥0∞) (x : ι → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Discrete.Nd σ x) * kS σ v B g x

theorem Nd_nonneg {σ : ι → ℝ} (hσ : ∀ k, 0 < σ k) (x : ι → ℝ) : 0 ≤ Discrete.Nd σ x := by
  unfold Discrete.Nd rho
  refine mul_nonneg (Finset.prod_nonneg fun k _ => ?_) (Real.exp_pos _).le
  have := hσ k; have := Real.pi_pos; positivity

theorem fS_mix {σ v : ι → ℝ} {B : ℝ} (hσ : ∀ k, 0 < σ k) (hB : 0 < B) (hb : nsq σ v < B ^ 2)
    {g : ℝ → ℝ≥0∞} (hg : Measurable g) (x : ι → ℝ) :
    fS σ v B g x =
      ∫⁻ θ, g θ * ENNReal.ofReal (cS σ v B) * ENNReal.ofReal (ashape (uS σ v B) (βS σ v B θ) x) := by
  unfold fS
  rw [kS_theta hB hb hg, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun θ => ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (Nd_nonneg hσ x), shape_eq hB hb x θ,
    ENNReal.ofReal_mul (cS_pos hσ hB hb).le]
  ring

end
section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem dot_mulVec_eq (M : Matrix ι ι ℝ) (x : ι → ℝ) : x ⬝ᵥ (M *ᵥ x) = ∑ i, ∑ k, x i * M i k * x k := by
  simp only [dotProduct, mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring

theorem dot_diag_eq (d x : ι → ℝ) : x ⬝ᵥ (diagonal d *ᵥ x) = ∑ i, x i ^ 2 * d i := by
  simp only [dotProduct, mulVec_diagonal]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem prec_ok {J : Type} [Fintype J] (u : J → ι → ℝ) (s0 : ι → ℝ)
    (hpos : ∀ y : ι → ℝ, y ≠ 0 → 0 < ∑ j, lin (u j) y ^ 2)
    (hup : ∀ y : ι → ℝ, ∑ j, lin (u j) y ^ 2 ≤ ∑ i, y i ^ 2 * (1 / s0 i ^ 2)) :
    (precOf u).PosDef ∧ (diagonal (fun i => 1 / s0 i ^ 2) - precOf u).PosSemidef := by
  have hH : (precOf u).IsHermitian := by
    ext i k; simp only [conjTranspose_apply, star_trivial, precOf]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  refine ⟨Matrix.posDef_iff_dotProduct_mulVec.2 ⟨hH, fun y hy => ?_⟩,
    PosSemidef.of_dotProduct_mulVec_nonneg ((isHermitian_diagonal_of_self_adjoint _ (by ext i; simp)).sub hH)
      fun y => ?_⟩
  · simp only [star_trivial]
    rw [dot_mulVec_eq, quad_precOf]; exact hpos y hy
  · simp only [star_trivial]
    rw [sub_mulVec, dotProduct_sub, dot_diag_eq, dot_mulVec_eq, quad_precOf]
    linarith [hup y]

theorem mix_coset {G T : Type} [AddCommGroup G] [MeasurableSpace T] {μ : Measure T} [SFinite μ]
    (Ab : (ι → ℤ) →+ G) (w : G) (Φ : T → (ι → ℝ) → ℝ≥0∞) (hΦ : Measurable (Function.uncurry Φ))
    (a b : ℝ≥0∞) (ha : a ≠ ⊤) (hb : b ≠ ⊤)
    (h : ∀ t, a * ∫⁻ x, Φ t x ≤ (∑' z : ι → ℤ, if Ab z = w then Φ t (fun i => z i) else 0) ∧
      (∑' z : ι → ℤ, if Ab z = w then Φ t (fun i => z i) else 0) ≤ b * ∫⁻ x, Φ t x) :
    a * ∫⁻ x, ∫⁻ t, Φ t x ∂μ ≤ (∑' z : ι → ℤ, if Ab z = w then ∫⁻ t, Φ t (fun i => z i) ∂μ else 0) ∧
      (∑' z : ι → ℤ, if Ab z = w then ∫⁻ t, Φ t (fun i => z i) ∂μ else 0) ≤ b * ∫⁻ x, ∫⁻ t, Φ t x ∂μ := by
  have hm : ∀ z : ι → ℤ, Measurable fun t => Φ t (fun i => z i) := fun z =>
    hΦ.comp (measurable_id.prodMk measurable_const)
  have e1 : (∑' z : ι → ℤ, if Ab z = w then ∫⁻ t, Φ t (fun i => z i) ∂μ else 0) =
      ∫⁻ t, ∑' z : ι → ℤ, (if Ab z = w then Φ t (fun i => z i) else 0) ∂μ := by
    rw [lintegral_tsum fun z => ?_]
    · refine tsum_congr fun z => ?_
      split_ifs <;> simp
    · split_ifs
      · exact (hm z).aemeasurable
      · exact aemeasurable_const
  have e2 : ∫⁻ x : ι → ℝ, ∫⁻ t, Φ t x ∂μ = ∫⁻ t, (∫⁻ x : ι → ℝ, Φ t x) ∂μ :=
    lintegral_lintegral_swap (f := fun x t => Φ t x) (hΦ.comp measurable_swap).aemeasurable
  rw [e1, e2]
  constructor
  · rw [← lintegral_const_mul' _ _ ha]
    exact lintegral_mono fun t => (h t).1
  · rw [← lintegral_const_mul' _ _ hb]
    exact lintegral_mono fun t => (h t).2

noncomputable def u2 (σ va vb : ι → ℝ) (B : ℝ) : Option ι ⊕ Option ι → ι → ℝ :=
  Sum.elim (uS σ va B) fun j k => -uS σ vb B j k

noncomputable def β2 (σ va vb : ι → ℝ) (B : ℝ) (c : ι → ℝ) (θ θ' : ℝ) : Option ι ⊕ Option ι → ℝ :=
  Sum.elim (βS σ va B θ) fun j => βS σ vb B θ' j - lin (uS σ vb B j) c

theorem lin_sub (u x y : ι → ℝ) : lin u (fun i => x i - y i) = lin u x - lin u y := by
  simp only [lin, mul_sub, Finset.sum_sub_distrib]

theorem ashape2 (σ va vb : ι → ℝ) (B : ℝ) (c : ι → ℝ) (θ θ' : ℝ) (x : ι → ℝ) :
    ashape (u2 σ va vb B) (β2 σ va vb B c θ θ') x =
      ashape (uS σ va B) (βS σ va B θ) x * ashape (uS σ vb B) (βS σ vb B θ') (fun i => c i - x i) := by
  unfold ashape
  rw [← Real.exp_add, Fintype.sum_sum_type]
  congr 1
  simp only [u2, β2, Sum.elim_inl, Sum.elim_inr, lin_sub]
  have : ∀ j, lin (fun k => -uS σ vb B j k) x = -lin (uS σ vb B j) x := fun j => by
    simp only [lin, neg_mul, Finset.sum_neg_distrib, mul_neg]
  simp only [this]
  rw [← add_div, ← neg_add]
  congr 2
  congr 1
  exact Finset.sum_congr rfl fun j _ => by ring

theorem continuous_βS (σ v : ι → ℝ) (B : ℝ) (j : Option ι) : Continuous fun θ => βS σ v B θ j := by
  cases j <;> simp only [βS] <;> fun_prop

theorem continuous_ashape_βS (σ v : ι → ℝ) (B : ℝ) :
    Continuous fun p : ℝ × (ι → ℝ) => ashape (uS σ v B) (βS σ v B p.1) p.2 := by
  unfold ashape lin
  refine Real.continuous_exp.comp (Continuous.div_const (Continuous.neg (continuous_finsetSum _ fun j _ =>
    Continuous.pow (Continuous.sub (continuous_finsetSum _ fun k _ => ?_)
      ((continuous_βS σ v B j).comp continuous_fst)) 2)) 2)
  exact continuous_const.mul ((continuous_apply k).comp continuous_snd)

theorem sum_lin_uS' {σ v : ι → ℝ} {B : ℝ} (hB : 0 < B) (hb : nsq σ v < B ^ 2) (y : ι → ℝ) :
    ∑ j, lin (uS σ v B j) y ^ 2 = ipS σ y v ^ 2 / (B ^ 2 - nsq σ v) + nsq σ y := by
  rw [sum_lin_uS]
  congr 1
  have h0 : 0 < B ^ 2 - nsq σ v := by linarith
  unfold tS
  rw [mul_div_cancel₀ _ hB.ne', div_pow, Real.sq_sqrt h0.le]

theorem ipS_sq_le (σ y v : ι → ℝ) : ipS σ y v ^ 2 ≤ nsq σ y * nsq σ v := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => y i / σ i) (fun i => v i / σ i)
  unfold ipS nsq
  calc (∑ k, y k * v k / σ k ^ 2) ^ 2 = (∑ i, y i / σ i * (v i / σ i)) ^ 2 := by
        congr 1; refine Finset.sum_congr rfl fun i _ => ?_
        by_cases h : σ i = 0
        · simp [h]
        · field_simp
    _ ≤ _ := h
theorem nsq_nonnegS (σ y : ι → ℝ) : 0 ≤ nsq σ y := Finset.sum_nonneg fun i _ => sq_nonneg _

theorem one_term_le {σ v : ι → ℝ} {B ϖ : ℝ} (hB : 0 < B) (hϖ : 0 < ϖ) (hv : nsq σ v ≤ (1 - ϖ ^ 2) * B ^ 2)
    (y : ι → ℝ) : ipS σ y v ^ 2 / (B ^ 2 - nsq σ v) + nsq σ y ≤ nsq σ y / ϖ ^ 2 := by
  have h0 : ϖ ^ 2 * B ^ 2 ≤ B ^ 2 - nsq σ v := by linarith
  have hp : 0 < ϖ ^ 2 * B ^ 2 := by positivity
  have hc := ipS_sq_le σ y v
  have hy := nsq_nonnegS σ y
  have hvn := nsq_nonnegS σ v
  rw [div_add' _ _ _ (by linarith), div_le_div_iff₀ (by linarith) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left hv hy, mul_le_mul_of_nonneg_left h0 hy]

theorem sum_sq_div (σ y : ι → ℝ) (ϖ : ℝ) (hσ : ∀ k, 0 < σ k) (hϖ : 0 < ϖ) :
    ∑ i, y i ^ 2 * (1 / (ϖ / √2 * σ i) ^ 2) = 2 * nsq σ y / ϖ ^ 2 := by
  have e : 2 * nsq σ y / ϖ ^ 2 = ∑ i, (y i / σ i) ^ 2 * (2 / ϖ ^ 2) := by
    unfold nsq; rw [← Finset.sum_mul]; ring
  rw [e]
  refine Finset.sum_congr rfl fun i _ => ?_
  have := hσ i
  rw [div_pow, mul_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  field_simp

theorem nsq_pos {σ y : ι → ℝ} (hσ : ∀ k, 0 < σ k) (hy : y ≠ 0) : 0 < nsq σ y := by
  obtain ⟨i, hi⟩ : ∃ i, y i ≠ 0 := by by_contra h; push_neg at h; exact hy (funext h)
  unfold nsq
  exact lt_of_lt_of_le (by have := hσ i; positivity) (Finset.single_le_sum (fun j _ => sq_nonneg (y j / σ j))
    (Finset.mem_univ i))

end
section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem continuous_β2 (σ va vb : ι → ℝ) (B : ℝ) (c : ι → ℝ) (j : Option ι ⊕ Option ι) :
    Continuous fun t : ℝ × ℝ => β2 σ va vb B c t.1 t.2 j := by
  rcases j with j | j
  · exact (continuous_βS σ va B j).comp continuous_fst
  · exact ((continuous_βS σ vb B j).comp continuous_snd).sub continuous_const

theorem continuous_ashape2 (σ va vb : ι → ℝ) (B : ℝ) (c : ι → ℝ) :
    Continuous fun p : (ℝ × ℝ) × (ι → ℝ) => ashape (u2 σ va vb B) (β2 σ va vb B c p.1.1 p.1.2) p.2 := by
  unfold ashape lin
  refine Real.continuous_exp.comp (Continuous.div_const (Continuous.neg (continuous_finsetSum _ fun j _ =>
    Continuous.pow (Continuous.sub (continuous_finsetSum _ fun k _ => ?_)
      ((continuous_β2 σ va vb B c j).comp continuous_fst)) 2)) 2)
  exact continuous_const.mul ((continuous_apply k).comp continuous_snd)

theorem lin_neg (u x : ι → ℝ) : lin (fun k => -u k) x = -lin u x := by
  simp only [lin, neg_mul, Finset.sum_neg_distrib]

theorem prec_two {σ va vb : ι → ℝ} {B ϖ : ℝ} (hσ : ∀ k, 0 < σ k) (hϖ : 0 < ϖ) (hB : 0 < B)
    (hva : nsq σ va ≤ (1 - ϖ ^ 2) * B ^ 2) (hvb : nsq σ vb ≤ (1 - ϖ ^ 2) * B ^ 2) :
    (precOf (u2 σ va vb B)).PosDef ∧
      (diagonal (fun i => 1 / (ϖ / √2 * σ i) ^ 2) - precOf (u2 σ va vb B)).PosSemidef := by
  have ha : nsq σ va < B ^ 2 := by nlinarith [sq_pos_of_pos hϖ, sq_pos_of_pos hB]
  have hb : nsq σ vb < B ^ 2 := by nlinarith [sq_pos_of_pos hϖ, sq_pos_of_pos hB]
  have e : ∀ y, ∑ j, lin (u2 σ va vb B j) y ^ 2 =
      (ipS σ y va ^ 2 / (B ^ 2 - nsq σ va) + nsq σ y) + (ipS σ y vb ^ 2 / (B ^ 2 - nsq σ vb) + nsq σ y) := by
    intro y
    rw [Fintype.sum_sum_type, ← sum_lin_uS' hB ha, ← sum_lin_uS' hB hb]
    simp only [u2, Sum.elim_inl, Sum.elim_inr, lin_neg, neg_sq]
  refine prec_ok _ _ (fun y hy => ?_) (fun y => ?_)
  · rw [e]
    have h1 : 0 ≤ ipS σ y va ^ 2 / (B ^ 2 - nsq σ va) := div_nonneg (sq_nonneg _) (by linarith)
    have h2 : 0 ≤ ipS σ y vb ^ 2 / (B ^ 2 - nsq σ vb) := div_nonneg (sq_nonneg _) (by linarith)
    linarith [nsq_pos hσ hy]
  · rw [e, sum_sq_div σ y ϖ hσ hϖ]
    have h1 := one_term_le hB hϖ hva y
    have h2 := one_term_le hB hϖ hvb y
    have : 2 * nsq σ y / ϖ ^ 2 = nsq σ y / ϖ ^ 2 + nsq σ y / ϖ ^ 2 := by ring
    linarith

theorem prec_one {σ v : ι → ℝ} {B ϖ : ℝ} (hσ : ∀ k, 0 < σ k) (hϖ : 0 < ϖ) (hB : 0 < B)
    (hv : nsq σ v ≤ (1 - ϖ ^ 2) * B ^ 2) :
    (precOf (uS σ v B)).PosDef ∧ (diagonal (fun i => 1 / (ϖ / √2 * σ i) ^ 2) - precOf (uS σ v B)).PosSemidef := by
  have ha : nsq σ v < B ^ 2 := by nlinarith [sq_pos_of_pos hϖ, sq_pos_of_pos hB]
  refine prec_ok _ _ (fun y hy => ?_) (fun y => ?_)
  · rw [sum_lin_uS' hB ha]
    have h1 : 0 ≤ ipS σ y v ^ 2 / (B ^ 2 - nsq σ v) := div_nonneg (sq_nonneg _) (by linarith)
    linarith [nsq_pos hσ hy]
  · rw [sum_lin_uS' hB ha, sum_sq_div σ y ϖ hσ hϖ]
    have h1 := one_term_le hB hϖ hv y
    have := nsq_nonnegS σ y
    have : nsq σ y / ϖ ^ 2 ≤ 2 * nsq σ y / ϖ ^ 2 := by
      apply div_le_div_of_nonneg_right _ (by positivity); linarith
    linarith

theorem scale_bound {a b S I : ℝ≥0∞} (K : ℝ≥0∞) (h : a * I ≤ S ∧ S ≤ b * I) :
    a * (K * I) ≤ K * S ∧ K * S ≤ b * (K * I) := by
  constructor
  · rw [mul_left_comm]; gcongr; exact h.1
  · rw [mul_left_comm b]; gcongr; exact h.2

end
section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem ashape_nonneg {J : Type} [Fintype J] (u : J → ι → ℝ) (β : J → ℝ) (x : ι → ℝ) : 0 ≤ ashape u β x :=
  (Real.exp_pos _).le

theorem s0_pos {σ : ι → ℝ} {ϖ : ℝ} (hσ : ∀ k, 0 < σ k) (hϖ : 0 < ϖ) : ∀ k, 0 < ϖ / √2 * σ k :=
  fun k => mul_pos (div_pos hϖ (by positivity)) (hσ k)

theorem meas_f1 (σ v : ι → ℝ) (B : ℝ) {g : ℝ → ℝ≥0∞} (hg : Measurable g) (K : ℝ≥0∞) (x : ι → ℝ) :
    Measurable fun θ => g θ * K * ENNReal.ofReal (ashape (uS σ v B) (βS σ v B θ) x) :=
  (hg.mul_const K).mul (ENNReal.measurable_ofReal.comp
    ((continuous_ashape_βS σ v B).comp (continuous_id.prodMk continuous_const)).measurable)

theorem two_shape {G : Type} [AddCommGroup G] [Fintype G] {Ab : (ι → ℤ) →+ G} {σ va vb : ι → ℝ}
    {B ϖ ε : ℝ} (hA : Function.Surjective Ab) (hσ : ∀ k, 0 < σ k) (hϖ : 0 < ϖ) (hε : 0 ≤ ε)
    (hg : Theta.Good Ab (fun k => ϖ / √2 * σ k) ε) (hB : 0 < B)
    (hva : nsq σ va ≤ (1 - ϖ ^ 2) * B ^ 2) (hvb : nsq σ vb ≤ (1 - ϖ ^ 2) * B ^ 2)
    {ga gb : ℝ → ℝ≥0∞} (hga : Measurable ga) (hgb : Measurable gb) (w : G) (c : ι → ℝ) :
    ENNReal.ofReal ((1 - ε) / Fintype.card G) * ∫⁻ x, fS σ va B ga x * fS σ vb B gb (fun i => c i - x i) ≤
        (∑' z : ι → ℤ, if Ab z = w then
          fS σ va B ga (fun i => z i) * fS σ vb B gb (fun i => c i - z i) else 0) ∧
      (∑' z : ι → ℤ, if Ab z = w then
          fS σ va B ga (fun i => z i) * fS σ vb B gb (fun i => c i - z i) else 0) ≤
        ENNReal.ofReal ((1 + ε) / Fintype.card G) * ∫⁻ x, fS σ va B ga x * fS σ vb B gb (fun i => c i - x i) := by
  have ha : nsq σ va < B ^ 2 := by nlinarith [sq_pos_of_pos hϖ, sq_pos_of_pos hB]
  have hb : nsq σ vb < B ^ 2 := by nlinarith [sq_pos_of_pos hϖ, sq_pos_of_pos hB]
  set K : ℝ≥0∞ := ENNReal.ofReal (cS σ va B) * ENNReal.ofReal (cS σ vb B) with hK
  set Φ : ℝ × ℝ → (ι → ℝ) → ℝ≥0∞ := fun t x =>
    ga t.1 * gb t.2 * K * ENNReal.ofReal (ashape (u2 σ va vb B) (β2 σ va vb B c t.1 t.2) x) with hΦd
  have hF : ∀ x : ι → ℝ, fS σ va B ga x * fS σ vb B gb (fun i => c i - x i) = ∫⁻ t, Φ t x := by
    intro x
    rw [fS_mix hσ hB ha hga, fS_mix hσ hB hb hgb, Measure.volume_eq_prod,
      ← lintegral_prod_mul (meas_f1 σ va B hga _ x).aemeasurable (meas_f1 σ vb B hgb _ _).aemeasurable]
    refine lintegral_congr fun t => ?_
    simp only [hΦd, ashape2, ENNReal.ofReal_mul (ashape_nonneg _ _ _), hK]
    ring
  have hΦ : Measurable (Function.uncurry Φ) := by
    have h1 : Measurable fun p : (ℝ × ℝ) × (ι → ℝ) => ga p.1.1 := hga.comp measurable_fst.fst
    have h2 : Measurable fun p : (ℝ × ℝ) × (ι → ℝ) => gb p.1.2 := hgb.comp measurable_fst.snd
    have h3 := ENNReal.measurable_ofReal.comp (continuous_ashape2 σ va vb B c).measurable
    exact ((h1.mul h2).mul_const K).mul h3
  have hbd : ∀ t : ℝ × ℝ, ENNReal.ofReal ((1 - ε) / Fintype.card G) * ∫⁻ x, Φ t x ≤
      (∑' z : ι → ℤ, if Ab z = w then Φ t (fun i => z i) else 0) ∧
      (∑' z : ι → ℤ, if Ab z = w then Φ t (fun i => z i) else 0) ≤
        ENNReal.ofReal ((1 + ε) / Fintype.card G) * ∫⁻ x, Φ t x := by
    intro t
    have hp := prec_two hσ hϖ hB hva hvb
    have hgs := gs_aff (u2 σ va vb B) (β2 σ va vb B c t.1 t.2) w hA (s0_pos hσ hϖ) hε hg hp.1 hp.2
    have e1 : (∑' z : ι → ℤ, if Ab z = w then Φ t (fun i => z i) else 0) = ga t.1 * gb t.2 * K *
        ∑' z : ι → ℤ, if Ab z = w then
          ENNReal.ofReal (ashape (u2 σ va vb B) (β2 σ va vb B c t.1 t.2) fun i => z i) else 0 := by
      rw [← ENNReal.tsum_mul_left]
      refine tsum_congr fun z => ?_
      split_ifs <;> simp [hΦd]
    have e2 : ∫⁻ x, Φ t x = ga t.1 * gb t.2 * K *
        ∫⁻ x, ENNReal.ofReal (ashape (u2 σ va vb B) (β2 σ va vb B c t.1 t.2) x) :=
      lintegral_const_mul _ (ENNReal.measurable_ofReal.comp ((continuous_ashape2 σ va vb B c).comp
        (continuous_const.prodMk continuous_id)).measurable)
    rw [e1, e2]
    exact scale_bound _ ⟨hgs.1, hgs.2⟩
  have hm := mix_coset (μ := (volume : Measure (ℝ × ℝ))) Ab w Φ hΦ _ _ ENNReal.ofReal_ne_top
    ENNReal.ofReal_ne_top hbd
  simp only [← hF] at hm
  exact hm

theorem one_shape {G : Type} [AddCommGroup G] [Fintype G] {Ab : (ι → ℤ) →+ G} {σ v : ι → ℝ}
    {B ϖ ε : ℝ} (hA : Function.Surjective Ab) (hσ : ∀ k, 0 < σ k) (hϖ : 0 < ϖ) (hε : 0 ≤ ε)
    (hg : Theta.Good Ab (fun k => ϖ / √2 * σ k) ε) (hB : 0 < B) (hv : nsq σ v ≤ (1 - ϖ ^ 2) * B ^ 2)
    {g : ℝ → ℝ≥0∞} (hgm : Measurable g) (w : G) :
    ENNReal.ofReal ((1 - ε) / Fintype.card G) * ∫⁻ x, fS σ v B g x ≤
        (∑' z : ι → ℤ, if Ab z = w then fS σ v B g (fun i => z i) else 0) ∧
      (∑' z : ι → ℤ, if Ab z = w then fS σ v B g (fun i => z i) else 0) ≤
        ENNReal.ofReal ((1 + ε) / Fintype.card G) * ∫⁻ x, fS σ v B g x := by
  have ha : nsq σ v < B ^ 2 := by nlinarith [sq_pos_of_pos hϖ, sq_pos_of_pos hB]
  set Φ : ℝ → (ι → ℝ) → ℝ≥0∞ := fun θ x =>
    g θ * ENNReal.ofReal (cS σ v B) * ENNReal.ofReal (ashape (uS σ v B) (βS σ v B θ) x) with hΦd
  have hF : ∀ x : ι → ℝ, fS σ v B g x = ∫⁻ θ, Φ θ x := fun x => fS_mix hσ hB ha hgm x
  have hΦ : Measurable (Function.uncurry Φ) := by
    have h1 : Measurable fun p : ℝ × (ι → ℝ) => g p.1 := hgm.comp measurable_fst
    exact (h1.mul_const _).mul (ENNReal.measurable_ofReal.comp (continuous_ashape_βS σ v B).measurable)
  have hbd : ∀ θ : ℝ, ENNReal.ofReal ((1 - ε) / Fintype.card G) * ∫⁻ x, Φ θ x ≤
      (∑' z : ι → ℤ, if Ab z = w then Φ θ (fun i => z i) else 0) ∧
      (∑' z : ι → ℤ, if Ab z = w then Φ θ (fun i => z i) else 0) ≤
        ENNReal.ofReal ((1 + ε) / Fintype.card G) * ∫⁻ x, Φ θ x := by
    intro θ
    have hp := prec_one hσ hϖ hB hv
    have hgs := gs_aff (uS σ v B) (βS σ v B θ) w hA (s0_pos hσ hϖ) hε hg hp.1 hp.2
    have e1 : (∑' z : ι → ℤ, if Ab z = w then Φ θ (fun i => z i) else 0) = g θ * ENNReal.ofReal (cS σ v B) *
        ∑' z : ι → ℤ, if Ab z = w then ENNReal.ofReal (ashape (uS σ v B) (βS σ v B θ) fun i => z i) else 0 := by
      rw [← ENNReal.tsum_mul_left]
      refine tsum_congr fun z => ?_
      split_ifs <;> simp [hΦd]
    have e2 : ∫⁻ x, Φ θ x = g θ * ENNReal.ofReal (cS σ v B) *
        ∫⁻ x, ENNReal.ofReal (ashape (uS σ v B) (βS σ v B θ) x) :=
      lintegral_const_mul _ (ENNReal.measurable_ofReal.comp ((continuous_ashape_βS σ v B).comp
        (continuous_const.prodMk continuous_id)).measurable)
    rw [e1, e2]
    exact scale_bound _ ⟨hgs.1, hgs.2⟩
  have hm := mix_coset (μ := (volume : Measure ℝ)) Ab w Φ hΦ _ _ ENNReal.ofReal_ne_top
    ENNReal.ofReal_ne_top hbd
  simp only [← hF] at hm
  exact hm

end
end MomentMatching.Proof
end
