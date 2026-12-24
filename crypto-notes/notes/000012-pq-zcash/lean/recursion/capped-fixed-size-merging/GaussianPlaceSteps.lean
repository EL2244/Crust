import Mathlib
import DiscreteGaussianTails
import GammaMixtureScale
set_option linter.unusedSectionVars false
open Real

namespace GaussianCoinWalk
open MeasureTheory Set

open IntegerGaussian

variable {a : ℝ} {μ : Measure ℤ} [IsProbabilityMeasure μ]

/-! Ring form of the tail bound at one complex place: coordinates i and i+d/2 pair into Gaussian integers. -/
theorem split0 {α : Type} [MeasurableSpace α] [Countable α] [MeasurableSingletonClass α] (ν : Measure α) [IsProbabilityMeasure ν]
    {t : ℕ} (f : (Fin (t+1) → α) → ℝ) (h : ∀ ω, 0 ≤ f ω ∧ f ω ≤ 1) :
    ∫ ω, f ω ∂(Measure.pi fun _ => ν) = ∫ n, ∫ ω : Fin t → α, f ((0 : Fin (t+1)).insertNth n ω) ∂(Measure.pi fun _ => ν) ∂ν := by
  rw [← (measurePreserving_piFinSuccAbove (fun _ => ν) 0).symm.integral_comp']
  exact integral_prod _ (bdd _ _ fun _ => h _)
noncomputable def gi (p : ℤ × ℤ) : ℂ := p.1 + p.2 * Complex.I

theorem oneC (hμ : IsDG a μ) (ha : 0 < a) (X ε : ℝ) (hε : eps (a * (1 + X)) ≤ ε) (h1 : ε < 1) (θ : ℝ) (y η : ℂ) (h0 : 0 ≤ θ)
    (h : θ * (‖η‖^2 / (π * a)) ≤ X) :
    ∫ p, exp (-(θ * ‖y + gi p * η‖^2)) ∂μ.prod μ ≤
      (1 + ε)^2 * ((1 / √(1 + θ * (‖η‖^2 / (π * a))))^2 * exp (-(θ / (1 + θ * (‖η‖^2 / (π * a))) * ‖y‖^2))) := by
  have ε0 : 0 ≤ ε := (eps_nn _).trans hε
  obtain ⟨c, hc, e⟩ := Complex.exists_norm_mul_eq_self η
  obtain ⟨w, rfl⟩ : ∃ w, y = c * w := ⟨y / c, by rw [mul_div_cancel₀]; rintro rfl; simp at hc⟩
  have k : ∀ p, exp (-(θ * ‖c * w + gi p * η‖^2)) = exp (-(θ * (w.re + p.1 * ‖η‖)^2)) * exp (-(θ * (w.im + p.2 * ‖η‖)^2)) := fun p => by
    rw [← exp_add]; congr 1
    have : c * w + gi p * η = c * (w + gi p * ‖η‖) := by rw [mul_add, mul_left_comm, e]
    rw [this, norm_mul, hc, one_mul, Complex.sq_norm, Complex.normSq_apply]; simp [gi]; ring
  simp only [k]
  rw [integral_prod_mul (fun n : ℤ => exp (-(θ * (w.re + n * ‖η‖)^2))) (fun n : ℤ => exp (-(θ * (w.im + n * ‖η‖)^2)))]
  refine (mul_le_mul (one hμ ha X ε hε h1 θ _ _ h0 h) (one hμ ha X ε hε h1 θ _ _ h0 h)
    (integral_nonneg fun _ => (exp_pos _).le) (by positivity)).trans (le_of_eq ?_)
  rw [norm_mul, hc, one_mul, Complex.sq_norm w, Complex.normSq_apply, mul_add _ (w.re * _), neg_add, exp_add, ← pow_two, ← pow_two]; ring

noncomputable def zC {t : ℕ} (η : Fin t → ℂ) (ω : Fin t → ℤ × ℤ) : ℂ := ∑ k, gi (ω k) * η k
noncomputable abbrev Qt (μ : Measure ℤ) (t : ℕ) : Measure (Fin t → ℤ × ℤ) := Measure.pi fun _ => μ.prod μ
noncomputable abbrev Qut (μ : Measure ℤ) (u t : ℕ) : Measure (Fin u → Fin t → ℤ × ℤ) := Measure.pi fun _ => Qt μ t

theorem laneC (hμ : IsDG a μ) (ha : 0 < a) (X ε : ℝ) (hε : eps (a * (1 + X)) ≤ ε) (h1 : ε < 1) {t : ℕ} (η : Fin t → ℂ)
    (θ : ℝ) (y : ℂ) (h0 : 0 ≤ θ) (h : ∀ k, θ * (‖η k‖^2 / (π * a)) ≤ X) :
    ∫ ω, exp (-(θ * ‖y + zC η ω‖^2)) ∂Qt μ t ≤ ((1 + ε)^2)^t * ((1 / √(1 + θ * var a fun k => ‖η k‖))^2 *
      exp (-(θ / (1 + θ * var a fun k => ‖η k‖) * ‖y‖^2))) := by
  have := pi_pos
  have ε0 : 0 ≤ ε := (eps_nn _).trans hε
  induction t generalizing y with
  | zero => simp [zC, var]
  | succ t ih =>
    rw [split0 _ _ fun ω => e01 _ (by positivity)]
    have e : ∀ (n : ℤ × ℤ) (ω : Fin t → ℤ × ℤ), y + zC η ((0 : Fin (t+1)).insertNth n ω) = (y + gi n * η 0) + zC (fun k => η k.succ) ω := by
      intro n ω; simp [zC, Fin.sum_univ_succ, add_assoc, Fin.insertNth_zero']
    have v : (var a fun k => ‖η k‖) = var a (fun k : Fin t => ‖η k.succ‖) + ‖η 0‖ ^ 2 / (π * a) := by simp only [var, Fin.sum_univ_succ]; ring
    have v1 : 0 ≤ var a (fun k : Fin t => ‖η k.succ‖) := by unfold var; positivity
    have ih := fun y => ih (fun k => η k.succ) y fun k => h _
    rw [v]
    generalize var a (fun k : Fin t => ‖η k.succ‖) = v' at *
    have p : 0 < 1 + θ * v' := by positivity
    have o := oneC hμ ha X ε hε h1 (θ / (1 + θ * v')) y (η 0) (by positivity) (le_trans
      (mul_le_mul_of_nonneg_right (div_le_self h0 (by nlinarith)) (by positivity)) (h 0))
    simp only [e]
    refine (integral_mono_of_nonneg (.of_forall fun n => integral_nonneg fun _ => (exp_pos _).le)
      (((bdd (μ.prod μ) _ fun n => e01 (θ / (1 + θ * v') * ‖y + gi n * η 0‖^2) (by positivity)).const_mul _).const_mul _) (.of_forall fun n => ih _)).trans ?_
    rw [integral_const_mul, integral_const_mul]
    have v0 : 0 ≤ ‖η 0‖ ^ 2 / (π * a) := by positivity
    generalize ‖η 0‖ ^ 2 / (π * a) = v₀ at *
    have k : 1 + θ * (v' + v₀) = (1 + θ * v') * (1 + θ / (1 + θ * v') * v₀) := by field_simp; ring
    rw [k, sqrt_mul p.le, ← div_div θ]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left o (by positivity)) (by positivity)).trans (le_of_eq (by ring))

noncomputable def potC (k : ℕ) (r : ℝ) {u : ℕ} (y : Fin u → ℂ) : ℝ := min 1 ((2 * r^2 / (r^2 + ∑ j, ‖y j‖^2))^k)

/-- every step size occurs with multiplicity m (= d/2): smoothing is needed only up to X, the gain is 1 + mX. κ = k+1 ≤ u-1. -/
theorem walkC (hμ : IsDG a μ) (ha : 0 < a) (X m ε δ : ℝ) (hε : eps (a * (1 + X)) ≤ ε) (h1 : ε < 1) (hm : 0 < m) (hX : 3 ≤ m * X) {t u : ℕ}
    (k : ℕ) (hu : k + 2 ≤ u) (hδ : 2^(k+1) * (1 / (1 + m * X))^u ≤ δ / 4) (hδ1 : δ ≤ 1)
    (r : ℝ) (hr : 0 < r) (η : Fin t → ℂ) (mult : ∀ i, m * ‖η i‖^2 ≤ ∑ j, ‖η j‖^2) (y : Fin u → ℂ) :
    1 - potC (k+1) r y ≤ (1 + δ) * (1 - ∫ ρ, potC (k+1) r (fun j => y j + zC η (ρ j)) ∂Qut μ u t) + 2 * ((((1 + ε)^2)^t)^u - 1) := by
  have := pi_pos
  have ε0 : 0 ≤ ε := (eps_nn _).trans hε
  have K1 : 1 ≤ (((1 + ε)^2)^t)^u := one_le_pow₀ (one_le_pow₀ (one_le_pow₀ (by linarith)))
  have δ0 : 0 ≤ δ := by
    have : (0:ℝ) ≤ 2^(k+1) * (1 / (1 + m * X))^u := by
      have : 0 < 1 + m * X := by linarith
      positivity
    linarith
  have pm : ∀ y : Fin u → ℂ, 0 ≤ potC (k+1) r y ∧ potC (k+1) r y ≤ 1 := fun y => ⟨le_min zero_le_one (by positivity), min_le_left _ _⟩
  have E1 : ∫ ρ, potC (k+1) r (fun j => y j + zC η (ρ j)) ∂Qut μ u t ≤ 1 :=
    (integral_mono (bdd _ _ fun _ => pm _) (integrable_const 1) fun ω => (pm _).2).trans (by simp)
  by_cases hv : 0 < var a fun k => ‖η k‖
  swap
  · have s : ∑ k, ‖η k‖ ^ 2 = 0 := by
      by_contra c
      exact hv (div_pos (lt_of_le_of_ne (by positivity) (Ne.symm c)) (by positivity))
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)] at s
    have : ∀ ω, zC η ω = 0 := fun ω => Finset.sum_eq_zero fun k hk => by
      rw [norm_eq_zero.1 (pow_eq_zero_iff (by norm_num) |>.1 (s k hk)), mul_zero]
    simp only [this, add_zero, integral_const, probReal_univ, smul_eq_mul, one_mul]
    nlinarith [(pm y).2]
  have c := core (Qut μ u t) k (2 * u) (by omega) (r^2) (∑ j, ‖y j‖ ^ 2) _ (m * X) ((((1 + ε)^2)^t)^u) (by positivity) (by positivity) hv (by linarith) (by positivity)
    (fun ρ => ∑ j, ‖y j + zC η (ρ j)‖^2) Measurable.of_discrete (fun _ => by positivity) (fun θ h0 h => by
      simp only [Finset.mul_sum, ← Finset.sum_neg_distrib, exp_sum]
      rw [integral_fintype_prod_eq_prod (fun j (ω : Fin t → ℤ × ℤ) => exp (-(θ * ‖y j + zC η ω‖^2)))]
      refine (Finset.prod_le_prod₀ (fun k _ => integral_nonneg fun _ => (exp_pos _).le) fun j _ =>
        laneC hμ ha X ε hε h1 η θ (y j) h0.le fun i => le_of_mul_le_mul_left (le_trans ?_ h) hm).trans (le_of_eq ?_)
      · rw [mul_left_comm, ← mul_div_assoc, var]; gcongr; exact mult i
      · simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_mul])
  have d : ∫ ρ, potC (k+1) r (fun j => y j + zC η (ρ j)) ∂Qut μ u t ≤
      (2 * r^2)^(k+1) * ∫ ρ, (1 / (r^2 + ∑ j, ‖y j + zC η (ρ j)‖^2))^(k+1) ∂Qut μ u t := by
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg (.of_forall fun _ => (pm _).1)
      (.const_mul (.of_bound Measurable.of_discrete.aestronglyMeasurable ((1 / r^2)^(k+1)) (.of_forall fun ρ => ?_)) _)
      (.of_forall fun ρ => (min_le_right _ _).trans (le_of_eq (by simp only [← mul_pow, mul_one_div])))
    rw [Real.norm_of_nonneg (by positivity)]; gcongr; exact le_add_of_nonneg_right (by positivity)
  have e := d.trans (mul_le_mul_of_nonneg_left c (by positivity))
  rw [mul_left_comm, mul_add, ← mul_pow, mul_one_div, pow_mul, div_pow 1 (√_) 2, sq_sqrt (by linarith), one_pow] at e
  generalize ∫ ρ, potC (k+1) r (fun j => y j + zC η (ρ j)) ∂Qut μ u t = E at *
  generalize (((1 + ε)^2)^t)^u = K at *
  unfold potC
  have G0 : 0 ≤ (2 * r^2 / (r^2 + ∑ j, ‖y j‖ ^ 2))^(k+1) := by positivity
  rcases le_total 1 ((2 * r^2 / (r^2 + ∑ j, ‖y j‖ ^ 2))^(k+1)) with m' | m'
  · rw [min_eq_left m']; nlinarith
  rw [min_eq_right m']
  split_ifs at e with hh
  · nlinarith
  · have h2 : 2 * r^2 / (r^2 + ∑ j, ‖y j‖ ^ 2) ≤ 1/2 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith [sq_nonneg r]
    have G2 : (2 * r^2 / (r^2 + ∑ j, ‖y j‖ ^ 2))^(k+1) ≤ 1/2 :=
      (pow_le_of_le_one (by positivity) (by linarith) (by omega)).trans h2
    rw [mul_left_comm, ← mul_pow, show 2 * r^2 * (1 / r^2) = 2 by field_simp, mul_comm _ ((2:ℝ)^(k+1))] at e
    generalize (2 * r^2 / (r^2 + ∑ j, ‖y j‖ ^ 2))^(k+1) = G at *
    have : E ≤ G + δ / 4 + (K - 1) := by nlinarith
    nlinarith

/-- value at ζ of the ring element with coefficients (ω i).1 at X^i and (ω i).2 at X^(m+i), i < m, d = 2m -/
noncomputable def ev {m : ℕ} (ζ : ℂ) (ω : Fin m → ℤ × ℤ) : ℂ := ∑ i, (((ω i).1 : ℂ) * ζ^(i:ℕ) + (ω i).2 * ζ^(m + i))

/-- **Tail bound, ring form, one place** (ζ^m = i, so ζ^d = -1): ρ ∈ R^(u×t) with i.i.d. D_(Z,s) coefficients. -/
theorem place (hμ : IsDG a μ) (ha : 0 < a) (X ε δ : ℝ) (hε : eps (a * (1 + X)) ≤ ε) (h1 : ε < 1) {m t u : ℕ} (hX : 3 ≤ m * X)
    (k : ℕ) (hu : k + 2 ≤ u) (hδ : 2^(k+1) * (1 / (1 + m * X))^u ≤ δ / 4) (hδ1 : δ ≤ 1)
    (r : ℝ) (hr : 0 < r) (ζ : ℂ) (hζ : ζ^m = Complex.I) (η : Fin t → ℂ) (y : Fin u → ℂ) :
    1 - potC (k+1) r y ≤ (1 + δ) * (1 - ∫ ρ, potC (k+1) r
      (fun j => y j + ∑ l, ev ζ (fun i : Fin m => ρ j (finProdFinEquiv (l, i))) * η l) ∂Qut μ u (t * m)) + 2 * ((1 + ε)^(2 * (t * m) * u) - 1) := by
  have m0 : m ≠ 0 := by rintro rfl; norm_num at hX
  have n1 : ‖ζ‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg _) m0).1 (by rw [← norm_pow, hζ, Complex.norm_I])
  have := walkC hμ ha X m ε δ hε h1 (by positivity) hX k hu hδ hδ1 r hr
    (fun p : Fin (t * m) => ζ^((finProdFinEquiv.symm p).2 : ℕ) * η (finProdFinEquiv.symm p).1) (fun p => by
      rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
      simp only [Equiv.symm_apply_apply, norm_mul, norm_pow, n1, one_pow, one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact Finset.single_le_sum (f := fun l => (m:ℝ) * ‖η l‖^2) (fun _ _ => by positivity) (Finset.mem_univ _)) y
  rw [pow_mul, pow_mul]
  convert this using 8
  rw [zC, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  simp only [Equiv.symm_apply_apply, ev, Finset.sum_mul, gi, pow_add, hζ]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-! The order of divisibility by 1-X, read mod 2 in F_2[X] (X^d+1 = (X+1)^d). -/
theorem pinned {ι : Type} [Fintype ι] [DecidableEq ι] (p : ℝ) (hp : ∀ b : ZMod 2, ∫ n : ℤ, (if (n : ZMod 2) = b then (1:ℝ) else 0) ∂μ ≤ p)
    (J : ι → Prop) [DecidablePred J] (E : (ι → ℤ) → Prop) [DecidablePred E]
    (h : ∀ ω ω', E ω → E ω' → (∀ i, ¬ J i → ω i = ω' i) → ∀ i, J i → (ω i : ZMod 2) = ω' i) :
    ∫ ω, (if E ω then (1:ℝ) else 0) ∂(Measure.pi fun _ : ι => μ) ≤ p ^ Fintype.card {i // J i} := by
  have p0 : 0 ≤ p := (integral_nonneg fun _ => by positivity).trans (hp 0)
  rw [← (measurePreserving_piEquivPiSubtypeProd (fun _ : ι => μ) J).symm.integral_comp',
    integral_prod_symm _ (bdd _ _ fun _ => by split_ifs <;> simp)]
  refine (integral_mono_of_nonneg (.of_forall fun ω => integral_nonneg fun _ => by positivity) (integrable_const (p ^ Fintype.card {i // J i}))
    (.of_forall fun y => ?_)).trans (by simp)
  by_cases ex : ∃ x, E ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => ℤ) J).symm (x, y))
  swap
  · push Not at ex; simp only [ex]; simp; positivity
  obtain ⟨x0, h0⟩ := ex
  refine (integral_mono (g := fun x : {i // J i} → ℤ => ∏ i, if (x i : ZMod 2) = x0 i then (1:ℝ) else 0)
    (bdd _ _ fun _ => by split_ifs <;> simp) (bdd _ _ fun _ => by rw [Finset.prod_boole]; split_ifs <;> simp) fun x => ?_).trans ?_
  · simp only []
    split_ifs with c
    · refine le_of_eq (Finset.prod_eq_one fun i _ => ite_eq_left ?_).symm
      simpa [i.2] using h _ _ c h0 (fun i hi => by simp [hi]) i i.2
    · positivity
  · rw [integral_fintype_prod_eq_prod (fun (i : {i // J i}) (n : ℤ) => if (n : ZMod 2) = x0 i then (1:ℝ) else 0)]
    exact (Finset.prod_le_prod₀ (fun _ _ => integral_nonneg fun _ => by positivity) fun i _ => hp _).trans (by simp)

theorem parity (hμ : IsDG a μ) (ha : 0 < a) (ε : ℝ) (hε : eps (4 * a) ≤ ε) (h1 : ε < 1) (b : ZMod 2) :
    ∫ n : ℤ, (if (n : ZMod 2) = b then (1:ℝ) else 0) ∂μ ≤ (1 + ε) / 2 :=
  sparse hμ ha ε hε h1 _ fun n p q => by rw [← p] at q; simp at q

open Polynomial
abbrev F := (ZMod 2)[X]
noncomputable def pl {d : ℕ} (c : Fin d → ℤ) : F := ∑ i : Fin d, monomial (i:ℕ) (c i : ZMod 2)
noncomputable def stepF {u t d : ℕ} (Y : Fin u → F) (η : Fin t → F) (ρ : Fin u × Fin t × Fin d → ℤ) : Fin u → F :=
  fun j => Y j + ∑ l, pl (fun i => ρ (j, l, i)) * η l
def Dv {u : ℕ} (Y : Fin u → F) (n : ℕ) : Prop := ∀ j, (X - C 1)^n ∣ Y j
theorem pl_coeff {d : ℕ} (c : Fin d → ℤ) (n : ℕ) : (pl c).coeff n = if h : n < d then (c ⟨n, h⟩ : ZMod 2) else 0 := by
  simp only [pl, finsetSum_coeff, coeff_monomial]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨n, h⟩] <;> simp +contextual [Fin.ext_iff]
  · exact Finset.sum_eq_zero fun i _ => ite_eq_right (by have := i.2; omega)

open Classical in
theorem rise (p : ℝ) (hp : ∀ b : ZMod 2, ∫ n : ℤ, (if (n : ZMod 2) = b then (1:ℝ) else 0) ∂μ ≤ p) {u t d : ℕ}
    (Y : Fin u → F) (η : Fin t → F) (o j : ℕ) (hj : j + 1 ≤ d) (ho : ¬ Dv Y (o + 1)) :
    ∫ ρ, (if Dv (stepF Y η ρ) (o + (j + 1)) then (1:ℝ) else 0) ∂(Measure.pi fun _ : Fin u × Fin t × Fin d => μ) ≤ (p^u)^(j+1) := by
  have p0 : 0 ≤ p := (integral_nonneg fun _ => by positivity).trans (hp 0)
  by_cases hη : Dv η (o + 1)
  · have : ∀ ρ : Fin u × Fin t × Fin d → ℤ, ¬ Dv (stepF Y η ρ) (o + (j + 1)) := fun ρ c => ho fun i =>
      (dvd_add_left (Finset.dvd_sum fun l _ => (hη l).mul_left _)).1 ((pow_dvd_pow _ (by omega)).trans (c i))
    simp only [this]; simp; positivity
  obtain ⟨l, hl⟩ := not_forall.1 hη
  refine (pinned p hp (fun x => x.2.1 = l ∧ (x.2.2 : ℕ) < j + 1) _ fun ω ω' e e' ag x hx => ?_).trans (le_of_eq ?_)
  · obtain ⟨a, l', i⟩ := x
    obtain ⟨rfl, hi⟩ : l' = l ∧ (i:ℕ) < j + 1 := hx
    have d1 := dvd_sub (e a) (e' a)
    rw [stepF, stepF, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, Finset.sum_eq_single l' (fun k _ hk => by
      rw [show (fun i => ω (a, k, i)) = fun i => ω' (a, k, i) from funext fun i => ag _ fun c => hk c.1, sub_self]) (by simp),
      ← sub_mul] at d1
    have pr : Prime (X - C 1 : F) := prime_X_sub_C 1
    obtain ⟨e0, w, nw, hw⟩ := WfDvdMonoid.max_power_factor (a₀ := η l') (by rintro c; exact hl (c ▸ dvd_zero _)) pr.irreducible
    have le : e0 ≤ o := by
      by_contra c; exact hl (hw ▸ (pow_dvd_pow _ (by omega)).mul_right _)
    have d2 := (pow_dvd_pow _ (show e0 + (j + 1) ≤ o + (j + 1) by omega)).trans d1
    rw [hw, mul_left_comm, pow_add, mul_dvd_mul_iff_left (pow_ne_zero _ pr.ne_zero)] at d2
    have d3 := pr.pow_dvd_of_dvd_mul_right _ nw d2
    have z := eq_zero_of_dvd_of_degree_lt d3 (by
      rw [degree_pow, degree_X_sub_C, nsmul_one, degree_lt_iff_coeff_zero]
      intro n hn
      rw [coeff_sub, pl_coeff, pl_coeff]
      split_ifs with c
      · rw [ag _ fun c => by have := c.2; simp only at this; omega, sub_self]
      · simp)
    have := congrArg (coeff · i) (sub_eq_zero.1 z)
    simpa [pl_coeff] using this
  · rw [← pow_mul]; congr 1
    rw [show u * (j + 1) = Fintype.card (Fin u × Fin (j + 1)) by simp]
    exact Fintype.card_congr ⟨fun x => (x.1.1, ⟨x.1.2.2, by simpa using x.2.2⟩), fun x => ⟨(x.1, l, ⟨x.2, by have := x.2.2; omega⟩), rfl, by simpa using x.2.2⟩,
      by rintro ⟨⟨a, l', i⟩, rfl, h⟩; rfl, fun _ => rfl⟩

open Classical in
/-- min(d, ord_(1-X) Y) -/
noncomputable def ordc {u : ℕ} (d : ℕ) (Y : Fin u → F) : ℕ := Nat.findGreatest (Dv Y) d

/-- **ladder**: E 2^(ord') ≤ c 2^(ord), c = 1 + P/(1-2P), P = ((1+ε)/2)^u (c = 1 + 1/(2^u-2) at ε = 0); s ≥ 2η_ε(Z). -/
theorem ladder (hμ : IsDG a μ) (ha : 0 < a) (ε : ℝ) (hε : eps (4 * a) ≤ ε) (h1 : ε < 1) {u t d : ℕ} (P : ℝ) (hP : P = ((1 + ε) / 2)^u)
    (h2 : 2 * P < 1) (Y : Fin u → F) (η : Fin t → F) :
    ∫ ρ, (2:ℝ)^ordc d (stepF Y η ρ) ∂(Measure.pi fun _ : Fin u × Fin t × Fin d => μ) ≤ (1 + P / (1 - 2 * P)) * 2^ordc d Y := by
  classical
  have ε0 : 0 ≤ ε := (eps_nn _).trans hε
  have P0 : 0 ≤ P := by rw [hP]; positivity
  set o := ordc d Y with ho
  have ib : ∀ j, Integrable (fun ρ : Fin u × Fin t × Fin d → ℤ => (2:ℝ)^j * if Dv (stepF Y η ρ) (o + (j + 1)) then (1:ℝ) else 0) (Measure.pi fun _ => μ) :=
    fun j => (bdd _ _ fun _ => by split_ifs <;> simp).const_mul _
  have is := integrable_finsetSum (Finset.range (d - o)) fun j _ => ib j
  refine (integral_mono_of_nonneg (.of_forall fun _ => by positivity) (((integrable_const 1).add is).mul_const (2^o)) (.of_forall fun ρ => ?_)).trans ?_
  · simp only [Pi.add_apply]
    have dv : Dv (stepF Y η ρ) (ordc d (stepF Y η ρ)) := Nat.findGreatest_spec (P := Dv _) (Nat.zero_le _) fun _ => by simp
    have ld : ordc d (stepF Y η ρ) ≤ d := Nat.findGreatest_le d
    generalize ordc d (stepF Y η ρ) = o' at *
    have : (2:ℝ)^(o' - o) ≤ 1 + ∑ j ∈ Finset.range (d - o), (2:ℝ)^j * if Dv (stepF Y η ρ) (o + (j + 1)) then (1:ℝ) else 0 := by
      have g := geom_sum_eq (x := (2:ℝ)) (by norm_num) (o' - o)
      have : ∑ j ∈ Finset.range (o' - o), (2:ℝ)^j ≤ _ := (Finset.sum_congr rfl fun j hj => by
          rw [ite_eq_left (show Dv (stepF Y η ρ) (o + (j + 1)) from fun i => (pow_dvd_pow _ (by have := Finset.mem_range.1 hj; omega)).trans (dv i)), mul_one]).le.trans
        (Finset.sum_le_sum_of_subset_of_nonneg (f := fun j => (2:ℝ)^j * if Dv (stepF Y η ρ) (o + (j + 1)) then (1:ℝ) else 0)
          (Finset.range_subset_range.2 (show o' - o ≤ d - o by omega)) fun _ _ _ => by positivity)
      linarith
    refine le_trans ?_ (mul_le_mul_of_nonneg_right this (by positivity))
    rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega)
  · simp only [Pi.add_apply]
    rw [integral_mul_const, integral_add (integrable_const 1) is, integral_finsetSum _ fun j _ => ib j]
    simp only [integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul]
    gcongr
    refine (Finset.sum_le_sum (g := fun j => P * (2 * P)^j) fun j hj => ?_).trans ?_
    · have := Finset.mem_range.1 hj
      have r := rise (d := d) _ (parity hμ ha ε hε h1) Y η o j (by omega) (Nat.findGreatest_is_greatest (P := Dv Y) (n := d) (Nat.lt_succ_self _) (by omega))
      rw [← hP] at r
      exact (mul_le_mul_of_nonneg_left r (by positivity)).trans (le_of_eq (by ring))
    · rw [← Finset.mul_sum, div_eq_mul_inv, ← tsum_geometric_of_lt_one (by positivity) h2]
      exact mul_le_mul_of_nonneg_left ((summable_geometric_of_lt_one (by positivity) h2).sum_le_tsum _ fun _ _ => by positivity) P0

/-- algebra of ring_class_bound and ring_coeff_lift: short lifts Y ρ ≡ Y₀ + ρη, all divisible by π^n, cross products too short to be nonzero multiples of q.
Then S is in one class of an ideal missing π^n, or of a proper ideal over q, or η ≡ κ with Y ρ - Y ρ' = (ρ-ρ')κ exactly. -/
theorem ring_lift_alg {R : Type*} [CommRing R] [IsDomain R] (q pn η Y₀ : R) (hn : pn ≠ 0) (S : Set R) (Y : R → R)
    (hY : ∀ ρ ∈ S, q ∣ Y ρ - (Y₀ + ρ * η)) (hp : ∀ ρ ∈ S, pn ∣ Y ρ)
    (short : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, q ∣ (a - b) * (Y c - Y d) - (c - d) * (Y a - Y b) →
      (a - b) * (Y c - Y d) = (c - d) * (Y a - Y b)) :
    (∃ I : Ideal R, (pn ∉ I ∨ (q ∈ I ∧ I ≠ ⊤)) ∧ ∀ a ∈ S, ∀ b ∈ S, a - b ∈ I) ∨
      ∃ κ, q ∣ η - κ ∧ ∀ a ∈ S, ∀ b ∈ S, Y a - Y b = (a - b) * κ := by
  by_cases h : ∃ c ∈ S, ∃ d ∈ S, c - d ≠ 0
  swap
  · push Not at h
    exact .inl ⟨⊥, .inl hn, h⟩
  obtain ⟨c, hc, d, hd, ne⟩ := h
  have df : ∀ a ∈ S, ∀ b ∈ S, q ∣ (Y a - Y b) - (a - b) * η := fun a ha b hb => by
    convert dvd_sub (hY a ha) (hY b hb) using 1; ring
  have cr : ∀ a ∈ S, ∀ b ∈ S, (a - b) * (Y c - Y d) = (c - d) * (Y a - Y b) := fun a ha b hb =>
    short a ha b hb c hc d hd (by convert dvd_sub ((df c hc d hd).mul_left (a - b)) ((df a ha b hb).mul_left (c - d)) using 1; ring)
  by_cases i : (c - d) ∣ Y c - Y d
  · obtain ⟨κ, hκ⟩ := i
    have ex : ∀ a ∈ S, ∀ b ∈ S, Y a - Y b = (a - b) * κ := fun a ha b hb =>
      mul_left_cancel₀ ne (by rw [← cr a ha b hb, hκ]; ring)
    by_cases k : q ∣ η - κ
    · exact .inr ⟨κ, k, ex⟩
    · refine .inl ⟨(Ideal.span {q}).colon {η - κ}, .inr ⟨?_, fun t => k ?_⟩, fun a ha b hb => ?_⟩
      · simp [Ideal.mem_span_singleton]
      · simpa [Ideal.mem_span_singleton] using (Ideal.eq_top_iff_one _).1 t
      · simp only [Submodule.mem_colon_singleton, Ideal.mem_span_singleton, smul_eq_mul]
        convert (df a ha b hb).neg_right using 1; rw [ex a ha b hb]; ring
  · refine .inl ⟨(Ideal.span {pn * (c - d)}).colon {Y c - Y d}, .inl fun m => i ?_, fun a ha b hb => ?_⟩
    · simpa [Ideal.mem_span_singleton, mul_dvd_mul_iff_left hn] using m
    · simp only [Submodule.mem_colon_singleton, Ideal.mem_span_singleton, smul_eq_mul]
      rw [cr a ha b hb, mul_comm pn]; exact mul_dvd_mul_left _ (dvd_sub (hp a ha) (hp b hb))

theorem no_small_prime : ∀ k : ℕ, k < 2 → ¬ IsPrimePow (128 * k + 1) := by decide +kernel
end GaussianCoinWalk
#print axioms GaussianCoinWalk.place
#print axioms GaussianCoinWalk.ladder
#print axioms GaussianCoinWalk.ring_lift_alg
#print axioms GaussianCoinWalk.no_small_prime
