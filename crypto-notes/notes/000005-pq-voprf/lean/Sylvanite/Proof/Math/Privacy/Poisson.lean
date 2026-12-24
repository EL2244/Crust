import Sylvanite.Proof.Math.Privacy.Close
import Sylvanite.Spec.Lemmas.Math.Projection.Theta
/-! # One-dimensional Gaussian sums and the discrete Gaussian laws -/

namespace Sylvanite.Privacy

open scoped ENNReal BigOperators
open Real

theorem rho_add (x y : ℝ) : rho (x + y) = rho x * rho y := by
  unfold rho
  rw [← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add]; congr 2; ring

@[simp] theorem rho_zero : rho 0 = 1 := by simp [rho]

theorem rho_ne_zero (x : ℝ) : rho x ≠ 0 := by
  simp [rho, exp_pos]

theorem rho_sum {ι : Type*} (S : Finset ι) (f : ι → ℝ) :
    rho (∑ i ∈ S, f i) = ∏ i ∈ S, rho (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, rho_add, ih]

theorem eps1_nonneg (η : ℝ) : 0 ≤ eps1 η :=
  mul_nonneg two_pos.le (tsum_nonneg fun _ => (exp_pos _).le)

theorem eps1_term_le (η : ℝ) (j : ℕ) :
    exp (-π * η ^ 2 * ((j : ℝ) + 1) ^ 2) ≤ exp (-π * η ^ 2) * (exp (-π * η ^ 2) ^ 3) ^ j := by
  rw [← pow_mul, ← exp_nat_mul, ← exp_add]
  apply exp_le_exp.2
  have h : (j : ℝ) ≤ (j : ℝ) ^ 2 := by exact_mod_cast Nat.le_self_pow two_ne_zero j
  have h2 : 0 ≤ π * η ^ 2 := by have := pi_pos; positivity
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left h h2]

theorem exp_eta_lt_one {η : ℝ} (hη : 0 < η) : exp (-π * η ^ 2) < 1 := by
  rw [exp_lt_one_iff]
  have : 0 < π * η ^ 2 := by have := pi_pos; positivity
  linarith

theorem summable_eps1 {η : ℝ} (hη : 0 < η) :
    Summable fun j : ℕ => exp (-π * η ^ 2 * ((j : ℝ) + 1) ^ 2) :=
  Summable.of_nonneg_of_le (fun _ => (exp_pos _).le) (eps1_term_le η)
    ((summable_geometric_of_lt_one (by positivity)
      (pow_lt_one₀ (exp_pos _).le (exp_eta_lt_one hη) three_ne_zero)).mul_left _)

theorem eps1_le {η : ℝ} (hη : 0 < η) :
    eps1 η ≤ 2 * exp (-π * η ^ 2) / (1 - exp (-π * η ^ 2) ^ 3) := by
  have h3 := pow_lt_one₀ (exp_pos _).le (exp_eta_lt_one hη) three_ne_zero
  have hg := (hasSum_geometric_of_lt_one (by positivity) h3).mul_left (exp (-π * η ^ 2))
  have := hasSum_le (eps1_term_le η) (summable_eps1 hη).hasSum hg
  unfold eps1
  rw [mul_div_assoc, div_eq_mul_inv]
  linarith

theorem eps1_anti {η s : ℝ} (hη : 0 < η) (hs : η ≤ s) : eps1 s ≤ eps1 η := by
  unfold eps1
  refine mul_le_mul_of_nonneg_left ((summable_eps1 (hη.trans_le hs)).tsum_le_tsum
    (fun j => exp_le_exp.2 ?_) (summable_eps1 hη)) two_pos.le
  have h : η ^ 2 ≤ s ^ 2 := by gcongr
  have := pi_pos
  have : π * η ^ 2 * ((j : ℝ) + 1) ^ 2 ≤ π * s ^ 2 * ((j : ℝ) + 1) ^ 2 := by gcongr
  linarith

/-- If k ln 2 ≤ π η² (with rational bounds on both constants) and k ≥ 4, then
eps1 η ≤ 2 · 2^-k · (1 + 2^-10). -/
theorem eps1_le_two_pow {η : ℝ} (hη : 0 < η) {k : ℕ} (hk : 4 ≤ k)
    (h : k * 0.6931471808 ≤ 3.141592 * η ^ 2) :
    eps1 η ≤ 2 * (1 / 2) ^ k * (1 + 1 / 1024) := by
  have hx : exp (-π * η ^ 2) ≤ (1 / 2) ^ k := by
    have h1 : (1 / 2 : ℝ) ^ k = exp (-(k * log 2)) := by
      rw [exp_neg, exp_nat_mul, exp_log two_pos]; simp
    rw [h1]
    apply exp_le_exp.2
    have h2 := log_two_lt_d9
    have h3 := pi_gt_d6
    have h4 : (k : ℝ) * log 2 ≤ k * 0.6931471808 := by gcongr
    have h5 : 3.141592 * η ^ 2 ≤ π * η ^ 2 := by gcongr
    linarith
  have hy : (1 / 2 : ℝ) ^ k ≤ 1 / 16 :=
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) hk).trans_eq (by norm_num)
  have h3 : exp (-π * η ^ 2) ^ 3 ≤ (1 / 16) ^ 3 := by gcongr; exact hx.trans hy
  refine (eps1_le hη).trans ?_
  rw [div_le_iff₀ (by linarith [show ((1:ℝ) / 16) ^ 3 < 1 by norm_num])]
  have hp : 0 < (1 / 2 : ℝ) ^ k := by positivity
  have : (1:ℝ) ≤ (1 + 1 / 1024) * (1 - exp (-π * η ^ 2) ^ 3) := by nlinarith
  nlinarith

theorem hasSum_int_exp {s : ℝ} (hs : 0 < s) :
    HasSum (fun m : ℤ => exp (-π * s ^ 2 * (m : ℝ) ^ 2)) (1 + eps1 s) := by
  have h := (summable_eps1 hs).hasSum
  have h0 : HasSum (fun m : ℕ => exp (-π * s ^ 2 * (((m : ℤ) : ℝ)) ^ 2))
      ((∑' j : ℕ, exp (-π * s ^ 2 * ((j : ℝ) + 1) ^ 2)) + 1) := by
    rw [← hasSum_nat_add_iff' 1]
    simpa using h
  have h1 : HasSum (fun m : ℕ => exp (-π * s ^ 2 * (((-(m + 1) : ℤ) : ℝ)) ^ 2))
      (∑' j : ℕ, exp (-π * s ^ 2 * ((j : ℝ) + 1) ^ 2)) := by
    convert h using 3 with m
    push_cast; ring
  convert HasSum.of_nat_of_neg_add_one
    (f := fun m : ℤ => exp (-π * s ^ 2 * (m : ℝ) ^ 2)) h0 h1 using 1
  unfold eps1; ring

theorem summable_exp_shift {s : ℝ} (hs : 0 < s) (c : ℝ) :
    Summable fun n : ℤ => exp (-π * ((n - c) ^ 2 / s ^ 2)) := by
  have := pi_pos
  refine (Math.Projection.summable_theta (t := π / s ^ 2) (by positivity) one_pos (-c)).congr
    fun n => ?_
  congr 1; ring

/-- The smoothing lemma in dimension one, over the reals. -/
theorem tsum_exp_one_dim {η s : ℝ} (hη : 0 < η) (hs : η ≤ s) (c : ℝ) :
    s * (1 - eps1 η) ≤ ∑' n : ℤ, exp (-π * ((n - c) ^ 2 / s ^ 2)) ∧
      ∑' n : ℤ, exp (-π * ((n - c) ^ 2 / s ^ 2)) ≤ s * (1 + eps1 η) := by
  have hπ := pi_pos
  have hs0 := hη.trans_le hs
  have H := Math.Projection.hasSum_theta (t := π / s ^ 2) (by positivity) one_pos (-c)
  have e1 : Math.Projection.theta (π / s ^ 2) 1 (-c) =
      ∑' n : ℤ, exp (-π * ((n - c) ^ 2 / s ^ 2)) := by
    refine tsum_congr fun n => ?_
    congr 1; ring
  have e2 : ∀ m : ℤ, Math.Projection.coef (π / s ^ 2) 1 m = s * exp (-π * s ^ 2 * (m : ℝ) ^ 2) := by
    intro m
    have : π / (π / s ^ 2) = s ^ 2 := by field_simp
    rw [Math.Projection.coef, this, sqrt_sq hs0.le, div_one]
    congr 2; field_simp
  rw [e1] at H
  simp_rw [e2] at H
  have G := (hasSum_int_exp hs0).mul_left s
  have ha := mul_le_mul_of_nonneg_left (eps1_anti hη hs) hs0.le
  constructor
  · have G0 : HasSum (fun m : ℤ => if m = 0 then 2 * s else 0) (2 * s) := hasSum_ite_eq _ _
    have := hasSum_le (fun m => ?_) (G0.sub G) H
    · linarith
    · split_ifs with h
      · subst h; simp; linarith
      · have : 0 ≤ s * exp (-π * s ^ 2 * (m : ℝ) ^ 2) := by positivity
        nlinarith [neg_one_le_cos (2 * π * m * -c / 1)]
  · have := hasSum_le (fun m => mul_le_of_le_one_right (by positivity) (cos_le_one _)) H G
    linarith

theorem tsum_rho_eq {s : ℝ} (hs : 0 < s) (c : ℝ) :
    ∑' n : ℤ, rho ((n - c) ^ 2 / s ^ 2) =
      ENNReal.ofReal (∑' n : ℤ, exp (-π * ((n - c) ^ 2 / s ^ 2))) :=
  (ENNReal.ofReal_tsum_of_nonneg (fun _ => (exp_pos _).le) (summable_exp_shift hs c)).symm

/-- The smoothing lemma in dimension one. -/
theorem tsum_rho_one_dim {η s : ℝ} (hη : 0 < η) (hs : η ≤ s) (c : ℝ) :
    ENNReal.ofReal (s * (1 - eps1 η)) ≤ ∑' n : ℤ, rho ((n - c) ^ 2 / s ^ 2) ∧
      ∑' n : ℤ, rho ((n - c) ^ 2 / s ^ 2) ≤ ENNReal.ofReal (s * (1 + eps1 η)) := by
  rw [tsum_rho_eq (hη.trans_le hs)]
  exact ⟨ENNReal.ofReal_le_ofReal (tsum_exp_one_dim hη hs c).1,
    ENNReal.ofReal_le_ofReal (tsum_exp_one_dim hη hs c).2⟩

theorem tsum_rho_ne_zero {α : Type*} [Nonempty α] (f : α → ℝ) : ∑' a, rho (f a) ≠ 0 := by
  rw [Ne, ENNReal.tsum_eq_zero]
  exact fun h => rho_ne_zero _ (h (Classical.arbitrary α))

theorem tsum_rho_ne_top {s : ℝ} (hs : 0 < s) (c : ℝ) :
    ∑' n : ℤ, rho ((n - c) ^ 2 / s ^ 2) ≠ ∞ := by
  rw [tsum_rho_eq hs]; exact ENNReal.ofReal_ne_top

theorem weighted_apply {α : Type*} [Zero α] {w : α → ℝ≥0∞} (h0 : ∑' a, w a ≠ 0)
    (hT : ∑' a, w a ≠ ∞) (a : α) : weighted w a = w a * (∑' a, w a)⁻¹ := by
  rw [weighted, dif_pos ⟨h0, hT⟩, PMF.normalize_apply]

theorem dGauss_apply {s : ℝ} (hs : 0 < s) (c : ℝ) (x : ℤ) :
    dGauss s c x = rho ((x - c) ^ 2 / s ^ 2) * (∑' n : ℤ, rho ((n - c) ^ 2 / s ^ 2))⁻¹ :=
  weighted_apply (tsum_rho_ne_zero _) (tsum_rho_ne_top hs c) x

section Vec
variable {ι : Type} [Fintype ι] {s : ι → ℝ}

theorem tsum_rho_vec (s c : ι → ℝ) :
    ∑' x : ι → ℤ, rho (∑ i, (x i - c i) ^ 2 / s i ^ 2) =
      ∏ i, ∑' n : ℤ, rho ((n - c i) ^ 2 / s i ^ 2) := by
  simp_rw [rho_sum]
  exact tsum_pi_prod (α := fun _ => ℤ) fun i n => rho ((n - c i) ^ 2 / s i ^ 2)

theorem tsum_rho_vec_ne_top (hs : ∀ i, 0 < s i) (c : ι → ℝ) :
    ∑' x : ι → ℤ, rho (∑ i, (x i - c i) ^ 2 / s i ^ 2) ≠ ∞ := by
  rw [tsum_rho_vec]
  exact ENNReal.prod_ne_top fun i _ => tsum_rho_ne_top (hs i) (c i)

theorem dGaussVec_apply (hs : ∀ i, 0 < s i) (c : ι → ℝ) (x : ι → ℤ) :
    dGaussVec s c x = rho (∑ i, (x i - c i) ^ 2 / s i ^ 2) *
      (∑' y : ι → ℤ, rho (∑ i, (y i - c i) ^ 2 / s i ^ 2))⁻¹ :=
  weighted_apply (tsum_rho_ne_zero _) (tsum_rho_vec_ne_top hs c) x

theorem dGaussVec_apply_prod (hs : ∀ i, 0 < s i) (c : ι → ℝ) (x : ι → ℤ) :
    dGaussVec s c x = ∏ i, dGauss (s i) (c i) (x i) := by
  rw [dGaussVec_apply hs, tsum_rho_vec, rho_sum, ENNReal.prod_inv_distrib, ← Finset.prod_mul_distrib]
  · exact Finset.prod_congr rfl fun i _ => (dGauss_apply (hs i) _ _).symm
  · intro i _ j _ _; exact Or.inl (tsum_rho_ne_zero _)

theorem dGaussVec_eq_piPMF (hs : ∀ i, 0 < s i) (c : ι → ℝ) :
    dGaussVec s c = piPMF fun i => dGauss (s i) (c i) :=
  PMF.ext fun x => dGaussVec_apply_prod hs c x

end Vec

theorem gaussOn_apply {G ι : Type*} [AddCommGroup G] [Fintype ι] (coord : G ≃+ (ι → ℤ))
    (s : ι → ℝ) (x : G) : gaussOn coord s x = dGaussVec s 0 (coord x) :=
  map_equiv_apply _ coord.symm.toEquiv x

/-- Coordinates on a product of two groups. -/
def coordProd {G₁ G₂ ι₁ ι₂ : Type*} [AddCommGroup G₁] [AddCommGroup G₂]
    (c₁ : G₁ ≃+ (ι₁ → ℤ)) (c₂ : G₂ ≃+ (ι₂ → ℤ)) : G₁ × G₂ ≃+ (ι₁ ⊕ ι₂ → ℤ) where
  toFun x := Sum.elim (c₁ x.1) (c₂ x.2)
  invFun y := (c₁.symm fun i => y (.inl i), c₂.symm fun i => y (.inr i))
  left_inv x := by simp
  right_inv y := by funext i; cases i <;> simp
  map_add' x y := by funext i; cases i <;> simp

@[simp] theorem coordProd_apply {G₁ G₂ ι₁ ι₂ : Type*} [AddCommGroup G₁] [AddCommGroup G₂]
    (c₁ : G₁ ≃+ (ι₁ → ℤ)) (c₂ : G₂ ≃+ (ι₂ → ℤ)) (x : G₁ × G₂) :
    coordProd c₁ c₂ x = Sum.elim (c₁ x.1) (c₂ x.2) := rfl

/-- Coordinates on a finite power of a group. -/
def coordPi {G ι : Type*} (κ : Type*) [AddCommGroup G] (c : G ≃+ (ι → ℤ)) :
    (κ → G) ≃+ (κ × ι → ℤ) where
  toFun x p := c (x p.1) p.2
  invFun y k := c.symm fun i => y (k, i)
  left_inv x := by funext k; simp
  right_inv y := by funext p; simp
  map_add' x y := by funext p; simp

@[simp] theorem coordPi_apply {G ι : Type*} (κ : Type*) [AddCommGroup G] (c : G ≃+ (ι → ℤ))
    (x : κ → G) (p : κ × ι) : coordPi κ c x p = c (x p.1) p.2 := rfl

theorem bind_map_prod_apply {α β : Type*} (p : PMF α) (q : PMF β) (x : α × β) :
    (p.bind fun a => q.map (a, ·)) x = p x.1 * q x.2 := by
  classical
  rw [PMF.bind_apply, tsum_eq_single x.1]
  · rw [PMF.map_apply, tsum_eq_single x.2]
    · simp
    · intro b hb
      rw [if_neg]
      intro h; exact hb (by rw [h])
  · intro a ha
    rw [PMF.map_apply, ENNReal.tsum_eq_zero.2, mul_zero]
    intro b
    rw [if_neg]
    intro h; exact ha (by rw [h])

theorem gaussOn_prod {G₁ G₂ : Type*} {ι₁ ι₂ : Type} [AddCommGroup G₁] [AddCommGroup G₂]
    [Fintype ι₁] [Fintype ι₂] (c₁ : G₁ ≃+ (ι₁ → ℤ)) (c₂ : G₂ ≃+ (ι₂ → ℤ))
    {s₁ : ι₁ → ℝ} {s₂ : ι₂ → ℝ} (h₁ : ∀ i, 0 < s₁ i) (h₂ : ∀ i, 0 < s₂ i) :
    gaussOn (coordProd c₁ c₂) (Sum.elim s₁ s₂) =
      (gaussOn c₁ s₁).bind fun a => (gaussOn c₂ s₂).map (a, ·) := by
  refine PMF.ext fun x => ?_
  rw [bind_map_prod_apply, gaussOn_apply, gaussOn_apply, gaussOn_apply, dGaussVec_apply_prod h₁,
    dGaussVec_apply_prod h₂, dGaussVec_apply_prod (by rintro (i | i) <;> simp [h₁, h₂]),
    Fintype.prod_sum_type]
  simp

theorem gaussOn_pi {G : Type*} {κ ι : Type} [AddCommGroup G] [Fintype κ] [Fintype ι]
    (c : G ≃+ (ι → ℤ)) {s : κ → ι → ℝ} (hs : ∀ k i, 0 < s k i) :
    gaussOn (coordPi κ c) (fun p => s p.1 p.2) = piPMF fun k => gaussOn c (s k) := by
  refine PMF.ext fun x => ?_
  rw [piPMF_apply, gaussOn_apply, dGaussVec_apply_prod (fun p : κ × ι => hs p.1 p.2),
    Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [gaussOn_apply, dGaussVec_apply_prod (hs k)]
  simp

theorem gaussOn_refl {ι : Type*} [Fintype ι] (s : ι → ℝ) :
    gaussOn (AddEquiv.refl (ι → ℤ)) s = dGaussVec s 0 :=
  PMF.ext fun x => gaussOn_apply _ s x

end Sylvanite.Privacy
