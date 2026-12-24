import MoulinCores.Proof.Rate.Plan
import MoulinCores.Proof.Gauss
import Common.Tools.GaussTail

/-! # Tilts of a Gaussian pair on a coset -/
noncomputable section
namespace MoulinCores.Rate
open Common Common.Gauss Function Classical
open Finset hiding image
open scoped ENNReal
variable {p : Profile}

/-- The factor of a fine matrix. -/
def fineFactor : ℝ≥0∞ := .ofReal ((1 + 1 / 2 ^ 100) / (1 - 1 / 2 ^ 100))
theorem Fine.smooths {A : Mat} (g : Fine A) : Smoothing.Smooths (1 / 2 ^ 100) 55000 250 A :=
  Smoothing.even_smooths _ _ _ A (by norm_num) (by norm_num) (by norm_num) g
theorem factor_le : fineFactor * (slight * (slight * fineFactor)) ≤ .ofReal (1 + bits 90) := by
  have e : bits 90 = 1 / 2 ^ 90 := by exact_mod_cast bits_nat 90
  have e' : bits 200 = 1 / 2 ^ 200 := by exact_mod_cast bits_nat 200
  rw [fineFactor, slight, e, e', ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_mul (by norm_num)]
  exact ENNReal.ofReal_le_ofReal (by norm_num)

/-- An exponential tilt moves the centre. -/
theorem gauss_tilt {s : ℝ} (hs : 3 ≤ s) (u θ : ℝ) (x : ℤ) : gauss s u x * .ofReal (Real.exp (θ * (x - u))) ≤
    ripple * (.ofReal (Real.exp (θ ^ 2 * s ^ 2 / 2)) * gauss s (u + θ * s ^ 2) x) := by
  have s0 : s ≠ 0 := by linarith
  have t0 := theta_pos' s0 u
  have t1 := theta_pos' s0 (u + θ * s ^ 2)
  have r := theta_div_le (a := 3) (by norm_num) hs (u + θ * s ^ 2) u
  have d0 := delta_nonneg 3
  have d1 := delta_lt_one (a := 3) (by norm_num)
  rw [gauss_apply s0, gauss_apply s0, ripple, ← ENNReal.ofReal_mul (div_nonneg (rho_pos _ _).le t0.le),
    ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (div_nonneg (by linarith) (by linarith))]
  refine ENNReal.ofReal_le_ofReal ?_
  have e : rho s (x - u) * Real.exp (θ * (x - u)) = Real.exp (θ ^ 2 * s ^ 2 / 2) * rho s (x - (u + θ * s ^ 2)) := by
    rw [rho, rho, ← Real.exp_add, ← Real.exp_add]; congr 1; field_simp; ring
  calc _ = theta s (u + θ * s ^ 2) / theta s u * (Real.exp (θ ^ 2 * s ^ 2 / 2) * (rho s (x - (u + θ * s ^ 2)) / theta s (u + θ * s ^ 2))) := by
        rw [div_mul_eq_mul_div, e]; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right r (mul_nonneg (Real.exp_pos _).le (div_nonneg (rho_pos _ _).le t1.le))

theorem tilt_one {s : ℝ} (hs : 3 ≤ s) (u : ℝ) (f : Tilt) (x : ℤ) : gauss s u x * f.at (x - u) ≤
    ripple * ∑ k, (f.c k * .ofReal (Real.exp (f.θ k ^ 2 * s ^ 2 / 2))) * gauss s (u + f.θ k * s ^ 2) x := by
  rw [Tilt.at, mul_sum, mul_sum]
  refine sum_le_sum fun k _ => ?_
  rw [mul_left_comm, mul_assoc, mul_left_comm ripple]
  exact mul_le_mul_right (gauss_tilt hs u _ x) _

theorem tilt_each {n : ℕ} {s : ℝ} (hs : 3 ≤ s) (u : Fin n → ℝ) (f : Fin n → Tilt) (x : Fin n → ℤ) :
    (∏ i, gauss s (u i) (x i)) * ∏ i, (f i).at (x i - u i) ≤ ripple ^ n * ∑ κ : Fin n → Fin 3,
      (∏ i, (f i).c (κ i) * .ofReal (Real.exp ((f i).θ (κ i) ^ 2 * s ^ 2 / 2))) * ∏ i, gauss s (u i + (f i).θ (κ i) * s ^ 2) (x i) := by
  rw [← prod_mul_distrib]
  refine (prod_le_prod' fun i _ => tilt_one hs (u i) (f i) (x i)).trans_eq ?_
  rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, Fintype.prod_sum]
  simp only [prod_mul_distrib]
theorem mass_each {n : ℕ} (s : ℝ) (f : Fin n → Tilt) :
    ∑ κ : Fin n → Fin 3, ∏ i, (f i).c (κ i) * .ofReal (Real.exp ((f i).θ (κ i) ^ 2 * s ^ 2 / 2)) = ∏ i, (f i).mass s := by
  simp only [Tilt.mass]; rw [Fintype.prod_sum]

theorem tilt_pair {n n' : ℕ} {s₁ s₂ : ℝ} (h1 : 3 ≤ s₁) (h2 : 3 ≤ s₂) (u₁ : Fin n → ℝ) (u₂ : Fin n' → ℝ) (f : Fin n → Tilt)
    (g : Fin n' → Tilt) (T : (Fin n → ℤ) × (Fin n' → ℤ) → Prop) {c : ℝ≥0∞}
    (hc : ∀ (v₁ : Fin n → ℝ) (v₂ : Fin n' → ℝ),
      ∑' Z, ((∏ i, gauss s₁ (v₁ i) (Z.1 i)) * ∏ i, gauss s₂ (v₂ i) (Z.2 i)) * ind (T Z) ≤ c) :
    ∑' Z, ((∏ i, gauss s₁ (u₁ i) (Z.1 i)) * ∏ i, gauss s₂ (u₂ i) (Z.2 i)) *
      (ind (T Z) * ((∏ i, (f i).at (Z.1 i - u₁ i)) * ∏ i, (g i).at (Z.2 i - u₂ i))) ≤
    ripple ^ (n + n') * c * ((∏ i, (f i).mass s₁) * ∏ i, (g i).mass s₂) := by
  let a (κ : Fin n → Fin 3) := ∏ i, (f i).c (κ i) * .ofReal (Real.exp ((f i).θ (κ i) ^ 2 * s₁ ^ 2 / 2))
  let b (κ : Fin n' → Fin 3) := ∏ i, (g i).c (κ i) * .ofReal (Real.exp ((g i).θ (κ i) ^ 2 * s₂ ^ 2 / 2))
  let P (κ : Fin n → Fin 3) (κ' : Fin n' → Fin 3) (Z : (Fin n → ℤ) × (Fin n' → ℤ)) : ℝ≥0∞ :=
    ((∏ i, gauss s₁ (u₁ i + (f i).θ (κ i) * s₁ ^ 2) (Z.1 i)) * ∏ i, gauss s₂ (u₂ i + (g i).θ (κ' i) * s₂ ^ 2) (Z.2 i)) * ind (T Z)
  have point (Z : (Fin n → ℤ) × (Fin n' → ℤ)) : ((∏ i, gauss s₁ (u₁ i) (Z.1 i)) * ∏ i, gauss s₂ (u₂ i) (Z.2 i)) *
      (ind (T Z) * ((∏ i, (f i).at (Z.1 i - u₁ i)) * ∏ i, (g i).at (Z.2 i - u₂ i))) ≤
      ripple ^ (n + n') * ∑ κ, ∑ κ', a κ * b κ' * P κ κ' Z := by
    by_cases h : T Z
    · rw [ind_pos h, one_mul, mul_mul_mul_comm]
      refine (mul_le_mul' (tilt_each h1 u₁ f Z.1) (tilt_each h2 u₂ g Z.2)).trans_eq ?_
      rw [mul_mul_mul_comm, ← pow_add, sum_mul_sum]
      refine congrArg _ (sum_congr rfl fun κ _ => sum_congr rfl fun κ' _ => ?_)
      simp only [P, ind_pos h, mul_one]
      rw [mul_mul_mul_comm]
    · simp [ind_neg h]
  refine (ENNReal.tsum_le_tsum point).trans ?_
  rw [ENNReal.tsum_mul_left, mul_assoc]
  refine mul_le_mul_right ?_ _
  rw [Summable.tsum_finsetSum fun _ _ => ENNReal.summable, ← mass_each, ← mass_each, sum_mul_sum, mul_sum]
  refine sum_le_sum fun κ _ => ?_
  rw [Summable.tsum_finsetSum fun _ _ => ENNReal.summable, mul_sum]
  refine sum_le_sum fun κ' _ => ?_
  rw [ENNReal.tsum_mul_left, mul_comm c]
  exact mul_le_mul_right (hc _ _) _

theorem coset_le {A : Mat} (hA : Fine A) {s₁ s₂ : ℝ} (h1 : 55000 ≤ s₁) (h2 : 250 ≤ s₂) (m : Vec 6 Fq) (v₁ : Vec 5 ℝ) (v₂ : Vec 6 ℝ) :
    mean (indep₂ (fun i => gauss s₁ (v₁ i)) fun i => gauss s₂ (v₂ i)) (fun Z => ind (image A Z = m)) ≤ fineFactor * unif (Vec 6 Fq) m := by
  have := (hA.smooths (fun _ => s₁, fun _ => s₂) (v₁, v₂) (fun _ => h1) fun _ => h2).1 m
  rwa [← mean_ind_eq, mean_map] at this
theorem mean_pair (p1 p2) (φ : Pair → ℝ≥0∞) : mean (indep₂ p1 p2) φ = ∑' Z : Pair, ((∏ i, p1 i (Z.1 i)) * ∏ i, p2 i (Z.2 i)) * φ Z :=
  tsum_congr fun Z => congrArg (· * φ Z) (indep₂_apply p1 p2 Z)
theorem ripple_all : ripple ^ (5 * 256 + 6 * 256) ≤ slight := ripple_pow_le (by norm_num)
/-- A product of tilts on one coset. -/
theorem tilt_coset {A : Mat} (hA : Fine A) {s₁ s₂ : ℝ} (h1 : 55000 ≤ s₁) (h2 : 250 ≤ s₂) (u₁ : Vec 5 ℝ) (u₂ : Vec 6 ℝ)
    (f : Vec 5 Tilt) (g : Vec 6 Tilt) (m : Vec 6 Fq) :
    mean (indep₂ (fun i => gauss s₁ (u₁ i)) fun i => gauss s₂ (u₂ i)) (fun Z => ind (image A Z = m) *
      ((∏ i, (f i).at (Z.1 i - u₁ i)) * ∏ i, (g i).at (Z.2 i - u₂ i))) ≤
    slight * (fineFactor * unif (Vec 6 Fq) m) * ((∏ i, (f i).mass s₁) * ∏ i, (g i).mass s₂) := by
  have := tilt_pair (by linarith) (by linarith) u₁ u₂ f g (image A · = m) fun v₁ v₂ =>
    (mean_pair ..).symm.trans_le (coset_le hA h1 h2 m v₁ v₂)
  refine ((mean_pair ..).trans_le this).trans ?_
  generalize fineFactor * unif (Vec 6 Fq) m = y
  generalize ((∏ i, (f i).mass s₁) * ∏ i, (g i).mass s₂) = z
  exact mul_le_mul_left (mul_le_mul_left ripple_all _) _

theorem sure_le (ok : p.Ok) : p.sure ≤ p.T := by have := ok.sizes.1; unfold Profile.sure; omega
theorem second_ge (ok : p.Ok) : 1200 ^ 2 ≤ p.T * p.dev.2 ^ 2 := (ok.summed (sure_le ok)).2
theorem wideShare_sq (ok : p.Ok) : wideShare p ^ 2 = p.T * p.dev.2 ^ 2 - 250 ^ 2 :=
  Real.sq_sqrt (by linarith [second_ge ok])
theorem wideShare_ge (ok : p.Ok) : 75 ≤ wideShare p := Real.le_sqrt_of_sq_le (by linarith [second_ge ok])
theorem response_at {π : Plan p} (hT : #π.honest = p.T) (u : Vec 5 ℝ) : π.response u = table.bind fun x =>
    indep₂ (fun i => gauss (√p.T * p.dev.1) (stepSize p.k * x i + π.offset u i)) fun _ => gauss (√p.T * p.dev.2) := by
  rw [response_eq, hT]; simp only [wide]

/-- Each coset has nearly its share of the response. -/
theorem coset_share (ok : p.Ok) {π : Plan p} (hT : #π.honest = p.T) (u : Vec 5 ℝ) {A : Mat} (hA : Fine A)
    (h1 : 55000 ≤ √p.T * p.dev.1) (m : Vec 6 Fq) :
    unif (Vec 6 Fq) m ≤ fineFactor * (π.response u).toOuterMeasure {Z | image A Z = m} := by
  have h2 : 250 ≤ √p.T * p.dev.2 := le_trans (by norm_num) (ok.rest_ge (sure_le ok)).2.2
  have r : RatioLe fineFactor (unif _) ((π.response u).map (image A)) := by
    rw [response_at hT u, PMF.map_bind, ← PMF.bind_const table (unif (Vec 6 Fq))]
    exact .bind_right _ fun x _ => (hA.smooths (fun _ => √p.T * p.dev.1, fun _ => √p.T * p.dev.2)
      (fun i => stepSize p.k * x i + π.offset u i, 0) (fun _ => h1) fun _ => h2).2
  have := r m
  rwa [← mean_ind_eq ((π.response u).map _), mean_map, mean_ind] at this
theorem coset_pos (ok : p.Ok) {π : Plan p} (hT : #π.honest = p.T) (u : Vec 5 ℝ) {A : Mat} (hA : Fine A)
    (h1 : 55000 ≤ √p.T * p.dev.1) (m : Vec 6 Fq) : (π.response u).toOuterMeasure {Z | image A Z = m} ≠ 0 := fun z => by
  have := coset_share ok hT u hA h1 m
  rw [z, mul_zero, nonpos_iff_eq_zero] at this
  exact PMF.mem_support_uniformOfFintype m this

/-- The second part of the response in two draws. -/
theorem response_split (ok : p.Ok) {π : Plan p} (hT : #π.honest = p.T) (u : Vec 5 ℝ) :
    RatioLe slight (π.response u) (table.bind fun x => (each _ fun _ => gauss (wideShare p)).bind fun b =>
      indep₂ (fun i => gauss (√p.T * p.dev.1) (stepSize p.k * x i + π.offset u i)) fun i => gauss 250 (b i)) := by
  have c := (conv_ripple (wideShare_ge ok) (b := 250) (by norm_num) (c := √p.T * p.dev.2)
    (lt_of_lt_of_le (by norm_num) (ok.rest_ge (sure_le ok)).2.2)
    (by rw [wideShare_sq ok, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; ring) 0 0).2
  rw [add_zero, ← bind_gauss (by norm_num)] at c
  rw [response_at hT u]
  refine .bind_right _ fun x _ => ?_
  have e : ((each _ fun _ => gauss (wideShare p)).bind fun b : Vec 6 ℤ =>
      indep₂ (fun i => gauss (√p.T * p.dev.1) (stepSize p.k * x i + π.offset u i)) fun i => gauss 250 (b i)) =
      indep₂ (fun i => gauss (√p.T * p.dev.1) (stepSize p.k * x i + π.offset u i)) fun _ => (gauss (wideShare p)).bind fun z => gauss 250 z := by
    refine ext_mean fun g => ?_
    rw [mean_indep₂, ← each_bind, mean_bind]
    simp only [mean_indep₂, mean_bind]
    exact mean_comm _ _ _
  rw [e]
  exact (ratioLe_indep₂ (fun _ => .refl _) fun _ => c).mono (by rw [one_pow, one_mul]; exact ripple_pow_le (by norm_num))

theorem tilted : Tilted := by
  intro p π u A m F f g ok hT hA h1 hF
  set X := mean table fun x => mean (each _ fun _ => gauss (wideShare p)) fun b =>
    (∏ i, (f x b i).mass (√p.T * p.dev.1)) * ∏ i, (g x b i).mass 250
  have top : (π.response u).toOuterMeasure {Z | image A Z = m} * mean (given (π.response u) (image A · = m)) F ≤
      slight * (slight * (fineFactor * unif (Vec 6 Fq) m) * X) := by
    rw [mul_mean_given]
    refine ((response_split ok hT u).mean_le _).trans (mul_le_mul_right ?_ _)
    rw [mean_bind, ← mean_mul]
    refine mean_mono _ fun x _ => ?_
    rw [mean_bind, ← mean_mul]
    refine mean_mono _ fun b _ => le_trans (mean_mono _ fun Z _ => ?_)
      (tilt_coset hA h1 le_rfl (fun i => stepSize p.k * x i + π.offset u i) (fun i => b i) (f x b) (g x b) m)
    split_ifs with h
    · rw [ind_pos h, one_mul]; exact hF x b Z
    · exact zero_le
  have u0 : unif (Vec 6 Fq) m ≠ 0 := PMF.mem_support_uniformOfFintype m
  refine (ENNReal.mul_le_mul_iff_right u0 (PMF.apply_ne_top _ _)).1 ?_
  calc _ ≤ fineFactor * (π.response u).toOuterMeasure {Z | image A Z = m} * mean (given (π.response u) (image A · = m)) F :=
        mul_le_mul_left (coset_share ok hT u hA h1 m) _
    _ ≤ fineFactor * (slight * (slight * (fineFactor * unif (Vec 6 Fq) m) * X)) := by rw [mul_assoc]; exact mul_le_mul_right top _
    _ = unif (Vec 6 Fq) m * (fineFactor * (slight * (slight * fineFactor)) * X) := by ring
    _ ≤ _ := mul_le_mul_right (mul_le_mul_left factor_le _) _

end MoulinCores.Rate
