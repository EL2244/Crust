import Mathlib
set_option linter.unusedSectionVars false
section
open Real Finset
namespace IntegerGaussian
/-- Gaussian weight of precision a = 1/s², centre c -/
noncomputable def w (a c x : ℝ) : ℝ := exp (-π * a * (x - c)^2)
noncomputable def Z (a c : ℝ) : ℝ := ∑' n : ℤ, w a c n
/-- discrete Gaussian D_(Z, a^(-1/2), c) -/
noncomputable def D (a c : ℝ) (n : ℤ) : ℝ := w a c n / Z a c
/-- ρ_(1/s)(Z∖0); s ≥ η_ε(Z) iff eps (1/s²) ≤ ε -/
noncomputable def eps (a : ℝ) : ℝ := ∑' n : ℤ, if n = 0 then 0 else exp (-π / a * (n:ℝ)^2)

theorem sm (a : ℝ) (ha : 0 < a) : Summable fun n : ℤ => exp (-π / a * (n:ℝ)^2) := by
  have := summable_pow_mul_jacobiTheta₂_term_bound 0 (T := 1 / a) (by positivity) 0
  refine this.congr fun n => ?_
  simp only [pow_zero, one_mul, mul_zero, zero_mul, sub_zero]; congr 1; ring
theorem sm' (a : ℝ) (ha : 0 < a) : Summable fun n : ℤ => if n = 0 then 0 else exp (-π / a * (n:ℝ)^2) :=
  (sm a ha).of_nonneg_of_le (fun n => by positivity) fun n => by split_ifs; exacts [(exp_pos _).le, le_rfl]
theorem eps_mono {a b : ℝ} (ha : 0 < a) (h : a ≤ b) : eps a ≤ eps b :=
  (sm' a ha).tsum_le_tsum (fun n => by
    split_ifs; · exact le_rfl
    refine exp_le_exp.2 (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
    rw [neg_div, neg_div, neg_le_neg_iff]; exact div_le_div_of_nonneg_left pi_pos.le ha h) (sm' b (by linarith))

/-- smoothing lemma for Z (Poisson) -/
theorem smooth (a c : ℝ) (ha : 0 < a) : |√a * Z a c - 1| ≤ eps a := by
  have p := Complex.tsum_exp_neg_quadratic (a := ((1 / a : ℝ) : ℂ)) (by rw [Complex.ofReal_re]; positivity) (Complex.I * c)
  have a0 : (a:ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have r : (1 / ((1 / a : ℝ) : ℂ) ^ (1 / 2 : ℂ) * ∑' n : ℤ, Complex.exp (-π / ((1 / a : ℝ) : ℂ) * (n + Complex.I * (Complex.I * c)) ^ 2))
      = ((√a * Z a c : ℝ) : ℂ) := by
    rw [Complex.ofReal_mul, Z, Complex.ofReal_tsum]
    congr 1
    · rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by simp, ← Complex.ofReal_cpow (by positivity), ← sqrt_eq_rpow]
      simp
    · congr 1; ext n
      rw [← mul_assoc, Complex.I_mul_I, w]; push_cast; congr 1; field_simp; ring
  rw [r] at p
  set f := fun n : ℤ => Complex.exp (-π * ((1 / a : ℝ) : ℂ) * n ^ 2 + 2 * π * (Complex.I * c) * n) with hf
  have nf : ∀ n, ‖f n‖ = exp (-π / a * (n:ℝ)^2) := fun n => by
    have : -π * ((1 / a : ℝ) : ℂ) * n ^ 2 + 2 * π * (Complex.I * c) * n = ((-π / a * (n:ℝ)^2 : ℝ) : ℂ) + ((2 * π * c * n : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    simp only [hf]
    rw [this, Complex.exp_add, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal, mul_one]
  have sf : Summable f := .of_norm (by simp only [nf]; exact sm a ha)
  rw [sf.tsum_eq_add_tsum_ite 0] at p
  have f0 : f 0 = 1 := by simp [hf]
  have : ((√a * Z a c - 1 : ℝ) : ℂ) = ∑' n, if n = 0 then 0 else f n := by
    rw [Complex.ofReal_sub, ← p, f0]; simp
  rw [← Real.norm_eq_abs, ← Complex.norm_real, this]
  refine tsum_of_norm_bounded (sm' a ha).hasSum fun n => ?_
  split_ifs; exacts [by simp, (nf n).le]

end IntegerGaussian
end
open Real

namespace LatticeThetaSums
open IntegerGaussian Matrix
noncomputable def gs {ι : Type} [Fintype ι] (Q : Matrix ι ι ℝ) (v : ι → ℝ) : ℝ := exp (-π * (v ⬝ᵥ Q *ᵥ v))
def re {ι : Type} (x : ι → ℤ) : ι → ℝ := fun i => x i
noncomputable def ee (x : ℝ) : ℂ := Complex.exp (2 * π * Complex.I * x)
theorem ee_add (x y : ℝ) : ee (x + y) = ee x * ee y := by rw [ee, ee, ee, ← Complex.exp_add]; push_cast; ring_nf
theorem ee_eq (x : ℝ) : ee x = Complex.exp (((2 * π * x : ℝ) : ℂ) * Complex.I) := by rw [ee]; push_cast; ring_nf
theorem ee_norm (x : ℝ) : ‖ee x‖ = 1 := by rw [ee_eq, Complex.norm_exp_ofReal_mul_I]
theorem gs_pos {ι : Type} [Fintype ι] (Q : Matrix ι ι ℝ) (v : ι → ℝ) : 0 < gs Q v := exp_pos _
theorem w_sum (a c : ℝ) (ha : 0 < a) : Summable fun n : ℤ => w a c n := by
  have h : ∀ (a x : ℝ), 0 < a → Summable fun n : ℕ => exp (-a * (n + x) ^ 2) := fun a x ha => by
    refine Summable.of_nonneg_of_le (fun _ => (exp_pos _).le) (fun n => ?_)
      ((summable_geometric_of_lt_one (exp_pos (-a)).le (exp_lt_one_iff.2 (by linarith))).mul_left (exp (a * (1 - x))))
    rw [← exp_nat_mul, ← exp_add]
    exact exp_le_exp.2 (by nlinarith [mul_nonneg ha.le (sq_nonneg (n + x - 1 / 2))])
  have p := mul_pos pi_pos ha
  refine Summable.of_nat_of_neg ?_ ?_
  · convert h _ (-c) p using 2; rw [w]; push_cast; ring_nf
  · convert h _ c p using 2; rw [w]; push_cast; ring_nf

theorem one (a c x : ℝ) (ha : 0 < a) :
    ∑' n : ℤ, (w a c n : ℂ) * ee (n * x) = ((1 / √a : ℝ) : ℂ) * ∑' m : ℤ, (w (1 / a) x m : ℂ) * ee ((x - m) * c) := by
  have p := Complex.tsum_exp_neg_quadratic (a := (a : ℂ)) (by simpa using ha) (a * c + Complex.I * x)
  have a0 : (a:ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by simp, ← Complex.ofReal_cpow ha.le, ← sqrt_eq_rpow] at p
  have q := congrArg (Complex.exp (-π * a * c^2) * ·) p
  simp only [mul_left_comm _ (1 / _ : ℂ), ← tsum_mul_left (a := Complex.exp _)] at q
  convert q using 2
  · funext n; rw [w, ee]; push_cast; rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
  · simp
  · congr 1; funext n; rw [w, ee]; push_cast; rw [← Complex.exp_add, ← Complex.exp_add]; congr 1
    field_simp; ring_nf; simp only [Complex.I_sq, Complex.I_pow_three, Complex.I_pow_four]; ring

theorem block {n : ℕ} (Q : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) (pd : Q.PosDef) :
    ∃ (D : Matrix (Fin n) (Fin n) ℝ) (g : Fin n → ℝ) (s : ℝ), D.PosDef ∧ 0 < s ∧ Q.det = s * D.det ∧
      (∀ x v, gs Q (Fin.cons x v) = w s 0 x * gs D (v + x • g)) ∧
      (∀ x v, gs Q⁻¹ (Fin.cons x v) = gs D⁻¹ v * w (1 / s) (v ⬝ᵥ g) x) := by
  set D := Q.submatrix Fin.succ Fin.succ with hD
  have pD : D.PosDef := pd.submatrix (Fin.succ_injective n)
  have uD := (isUnit_iff_isUnit_det _).1 pD.isUnit
  have uQ := (isUnit_iff_isUnit_det _).1 pd.isUnit
  have sy : ∀ i j, Q i j = Q j i := fun i j => by simpa using pd.isHermitian.apply j i
  set b : Fin n → ℝ := fun i => Q i.succ 0 with hb
  obtain ⟨g, hg⟩ : ∃ g, D *ᵥ g = b := ⟨D⁻¹ *ᵥ b, by rw [mulVec_mulVec, mul_nonsing_inv _ uD, one_mulVec]⟩
  have Dt : Dᵀ = D := by simpa using pD.isHermitian.eq
  have sD : ∀ a c, a ⬝ᵥ D *ᵥ c = c ⬝ᵥ D *ᵥ a := fun a c => by
    rw [dotProduct_mulVec, ← mulVec_transpose, Dt, dotProduct_comm]
  have mv : ∀ x v, Q *ᵥ (Fin.cons x v) = Fin.cons (Q 0 0 * x + v ⬝ᵥ b) (D *ᵥ (v + x • g)) := fun x v => by
    rw [mulVec_add, mulVec_smul, hg]
    ext i; refine Fin.cases ?_ (fun i => ?_) i
    · simp [mulVec, dotProduct, Fin.sum_univ_succ, hb, sy 0, mul_comm]
    · simp [mulVec, dotProduct, Fin.sum_univ_succ, hb, hD]; ring
  have cd : ∀ (x y : ℝ) (v u : Fin n → ℝ), (Fin.cons x v : Fin (n+1) → ℝ) ⬝ᵥ Fin.cons y u = x * y + v ⬝ᵥ u := fun x y v u => by
    simp [dotProduct, Fin.sum_univ_succ]
  have gD : ∀ (x : ℝ) v, g ⬝ᵥ D *ᵥ (v + x • g) = v ⬝ᵥ b + x * (g ⬝ᵥ b) := fun x v => by
    rw [sD, hg, add_dotProduct, smul_dotProduct, smul_eq_mul]
  have key : ∀ x v, (Fin.cons x v : Fin (n+1) → ℝ) ⬝ᵥ Q *ᵥ (Fin.cons x v) =
      (Q 0 0 - g ⬝ᵥ b) * x^2 + (v + x • g) ⬝ᵥ D *ᵥ (v + x • g) := fun x v => by
    rw [mv, cd, add_dotProduct, smul_dotProduct, gD, smul_eq_mul]; ring
  have s0 : 0 < Q 0 0 - g ⬝ᵥ b := by
    have := pd.dotProduct_mulVec_pos (x := Fin.cons 1 (-g)) (fun h => by simpa using congrFun h 0)
    rw [star_trivial, key] at this; simpa using this
  have key' : ∀ x v, (Fin.cons x v : Fin (n+1) → ℝ) ⬝ᵥ Q⁻¹ *ᵥ (Fin.cons x v) =
      v ⬝ᵥ D⁻¹ *ᵥ v + 1 / (Q 0 0 - g ⬝ᵥ b) * (x - v ⬝ᵥ g)^2 := fun x v => by
    obtain ⟨y, u, e⟩ : ∃ y u, Q⁻¹ *ᵥ (Fin.cons x v) = Fin.cons y u := ⟨_, _, (Fin.cons_self_tail _).symm⟩
    have e' : (Fin.cons x v : Fin (n+1) → ℝ) = Q *ᵥ Fin.cons y u := by
      rw [← e, mulVec_mulVec, mul_nonsing_inv _ uQ, one_mulVec]
    rw [e, e', dotProduct_comm, key]
    rw [mv, Fin.cons_inj] at e'
    rw [e'.1, e'.2, mulVec_mulVec, nonsing_inv_mul _ uD, one_mulVec, dotProduct_comm _ g, gD, dotProduct_comm (D *ᵥ _)]
    field_simp; ring
  refine ⟨D, g, _, pD, s0, ?_, fun x v => ?_, fun x v => ?_⟩
  · have := key' 1 0
    rw [show (Fin.cons 1 0 : Fin (n+1) → ℝ) = Pi.single 0 1 by ext i; refine Fin.cases ?_ (fun i => ?_) i <;> simp] at this
    simp only [single_one_dotProduct, mulVec_single_one, col_apply, inv_def, Matrix.smul_apply, adjugate_fin_succ_eq_det_submatrix,
      Ring.inverse_eq_inv', Fin.succAbove_zero, ← hD, zero_dotProduct, smul_eq_mul] at this
    have d := uQ.ne_zero
    simp at this
    field_simp at this; linarith
  · rw [gs, key, gs, w, ← exp_add]; congr 1; ring
  · rw [gs, key', gs, w, ← exp_add]; congr 1; ring

def ce (n : ℕ) : (Fin n → ℤ) × ℤ ≃ (Fin (n+1) → ℤ) := (Equiv.prodComm _ _).trans (Fin.consEquiv fun _ => ℤ)
theorem ce_re {n : ℕ} (y : Fin n → ℤ) (x : ℤ) (c : Fin (n+1) → ℝ) :
    re (ce n (y, x)) - c = Fin.cons (x - c 0) (re y - Fin.tail c) := by
  ext i; refine Fin.cases ?_ (fun i => ?_) i <;> simp [re, ce, Fin.consEquiv, Fin.tail]
theorem w_sh (a c d x : ℝ) : w a c (x - d) = w a (d + c) x := by rw [w, w]; ring_nf

theorem sumInv (n : ℕ) (Q : Matrix (Fin n) (Fin n) ℝ) (pd : Q.PosDef) (c : Fin n → ℝ) : Summable fun x => gs Q⁻¹ (re x - c) := by
  induction n with
  | zero => exact .of_finite
  | succ n ih =>
    obtain ⟨D, g, s, pD, s0, -, -, h⟩ := block Q pd
    have s1 : 0 < 1 / s := by positivity
    refine (ce n).summable_iff.1 ((summable_prod_of_nonneg fun _ => (gs_pos _ _).le).2 ?_)
    simp only [Function.comp, ce_re, h, w_sh, tsum_mul_left]
    refine ⟨fun y => (w_sum _ _ s1).mul_left _, ((ih D pD (Fin.tail c)).mul_right ((1 + eps (1 / s)) / √(1 / s))).of_nonneg_of_le
      (fun y => mul_nonneg (gs_pos _ _).le (tsum_nonneg fun _ => (exp_pos _).le)) fun y => mul_le_mul_of_nonneg_left ?_ (gs_pos _ _).le⟩
    rw [le_div_iff₀ (sqrt_pos.2 s1), mul_comm]
    have := (abs_le.1 (smooth (1 / s) (c 0 + (re y - Fin.tail c) ⬝ᵥ g) s1)).2
    rw [Z] at this; linarith
theorem sumN {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (pd : Q.PosDef) (c : Fin n → ℝ) : Summable fun x => gs Q (re x - c) := by
  have := sumInv n _ pd.inv c
  rwa [nonsing_inv_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 pd.isUnit)] at this
theorem sumC {X : Type} (f p : X → ℝ) (f0 : ∀ x, 0 ≤ f x) (s : Summable f) : Summable fun x => (f x : ℂ) * ee (p x) :=
  .of_norm (by simpa only [norm_mul, ee_norm, mul_one, Complex.norm_real, Real.norm_of_nonneg (f0 _)] using s)

theorem swap {A B : Type} (F : A × B → ℂ) (s : Summable F) : ∑' b, ∑' a, F (a, b) = ∑' a, ∑' b, F (a, b) :=
  Summable.tsum_comm (f := fun a b => F (a, b)) s
theorem smul2 {A B : Type} (f : A → ℝ) (g : B → ℝ) (f0 : ∀ a, 0 ≤ f a) (g0 : ∀ a, 0 ≤ g a) (s : Summable f) (t : Summable g) :
    Summable fun p : A × B => f p.1 * g p.2 := s.mul_of_nonneg t f0 g0
/-- **Poisson summation on Z^n for any positive definite form**, any centre c and phase x. -/
theorem poisson (n : ℕ) (Q : Matrix (Fin n) (Fin n) ℝ) (pd : Q.PosDef) (c x : Fin n → ℝ) :
    ∑' v, (gs Q (re v - c) : ℂ) * ee (re v ⬝ᵥ x) =
      ((1 / √Q.det : ℝ) : ℂ) * ∑' m, (gs Q⁻¹ (re m - x) : ℂ) * ee (-((re m - x) ⬝ᵥ c)) := by
  induction n with
  | zero => simp [gs]
  | succ n ih =>
    obtain ⟨D, g, s, pD, s0, dt, h, h'⟩ := block Q pd
    have S1 := (ce n).summable_iff.2 (sumC _ (fun v => re v ⬝ᵥ x) (fun _ => (gs_pos _ _).le) (sumN Q pd c))
    have S2 := (ce n).summable_iff.2 (sumC _ (fun m => -((re m - x) ⬝ᵥ c)) (fun _ => (gs_pos _ _).le) (sumInv _ Q pd x))
    rw [← (ce n).tsum_eq, ← (ce n).tsum_eq]
    refine (S1.tsum_prod.trans (swap _ S1).symm).trans (Eq.trans ?_ (congrArg _ S2.tsum_prod.symm))
    have d1 : ∀ y k, re (ce n (y, k)) ⬝ᵥ x = k * x 0 + re y ⬝ᵥ Fin.tail x := fun y k => by
      simp [dotProduct, Fin.sum_univ_succ, re, ce, Fin.consEquiv, Fin.tail]
    have d2 : ∀ (y : Fin n → ℝ) (k : ℝ), (Fin.cons k y : Fin (n+1) → ℝ) ⬝ᵥ c = k * c 0 + y ⬝ᵥ Fin.tail c := fun y k => by
      simp [dotProduct, Fin.sum_univ_succ, Fin.tail]
    simp only [Function.comp, ce_re, h, h', w_sh, d1, d2, add_zero]
    have a : ∀ k : ℤ, ∑' y, ((w s (c 0) k * gs D (re y - Fin.tail c + (k - c 0) • g) : ℝ) : ℂ) * ee (k * x 0 + re y ⬝ᵥ Fin.tail x) =
        ((1 / √D.det : ℝ) : ℂ) * ∑' m, ((gs D⁻¹ (re m - Fin.tail x) * w s (c 0) k : ℝ) : ℂ) *
          ee (-((re m - Fin.tail x) ⬝ᵥ Fin.tail c) - c 0 * ((re m - Fin.tail x) ⬝ᵥ g) + k * (x 0 + (re m - Fin.tail x) ⬝ᵥ g)) := fun k => by
      have := congrArg (((w s (c 0) k : ℂ) * ee (k * x 0)) * ·) (ih D pD (Fin.tail c - (k - c 0) • g) (Fin.tail x))
      simp only [mul_left_comm _ ((1 / √D.det : ℝ) : ℂ), ← tsum_mul_left (a := (w s (c 0) k : ℂ) * ee (k * x 0))] at this
      convert this using 3
      · rw [ee_add, sub_sub_eq_add_sub, add_sub_right_comm]; push_cast; ring
      · funext m
        rw [mul_mul_mul_comm, ← ee_add, Complex.ofReal_mul, mul_comm (w s (c 0) k : ℂ)]; congr 2
        simp only [dotProduct_sub, dotProduct_smul, smul_eq_mul]; ring
    simp only [a, tsum_mul_left]
    have S3 := sumC (fun p : (Fin n → ℤ) × ℤ => gs D⁻¹ (re p.1 - Fin.tail x) * w s (c 0) p.2)
      (fun p => -((re p.1 - Fin.tail x) ⬝ᵥ Fin.tail c) - c 0 * ((re p.1 - Fin.tail x) ⬝ᵥ g) + p.2 * (x 0 + (re p.1 - Fin.tail x) ⬝ᵥ g))
      (fun _ => mul_nonneg (gs_pos _ _).le (exp_pos _).le)
      (smul2 (fun m => gs D⁻¹ (re m - Fin.tail x)) (fun k : ℤ => w s (c 0) k) (fun _ => (gs_pos _ _).le) (fun _ => (exp_pos _).le) (sumInv _ D pD _) (w_sum s (c 0) s0))
    have S4 := swap _ S3
    simp only at S4
    rw [S4, dt, sqrt_mul s0.le, ← one_div_mul_one_div, mul_comm (1 / √s), Complex.ofReal_mul, mul_assoc,
      ← tsum_mul_left (a := ((1 / √s : ℝ) : ℂ))]
    congr 2; funext m
    have := congrArg (((gs D⁻¹ (re m - Fin.tail x) : ℂ) * ee (-((re m - Fin.tail x) ⬝ᵥ Fin.tail c) - c 0 * ((re m - Fin.tail x) ⬝ᵥ g))) * ·)
      (one s (c 0) (x 0 + (re m - Fin.tail x) ⬝ᵥ g) s0)
    simp only [mul_left_comm _ ((1 / √s : ℝ) : ℂ), ← tsum_mul_left (a := (gs D⁻¹ (re m - Fin.tail x) : ℂ) * ee _)] at this
    convert this using 3
    · rw [ee_add]; push_cast; ring
    · funext k
      rw [mul_mul_mul_comm, ← ee_add, Complex.ofReal_mul]; congr 2; ring

variable {n : ℕ}
/-- theta sum ρ(L - c) of the lattice with Gram matrix Q -/
noncomputable def th (Q : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ) : ℝ := ∑' v, gs Q (re v - c)
theorem ee0 : ee 0 = 1 := by simp [ee]
theorem re0 : re (0 : Fin n → ℤ) = 0 := by ext; simp [re]
theorem th_eq (Q : Matrix (Fin n) (Fin n) ℝ) (pd : Q.PosDef) (c : Fin n → ℝ) :
    ((√Q.det * th Q c : ℝ) : ℂ) = ∑' m, (gs Q⁻¹ (re m - 0) : ℂ) * ee (-((re m - 0) ⬝ᵥ c)) := by
  have := poisson n Q pd c 0
  simp only [dotProduct_zero, ee0, mul_one, ← Complex.ofReal_tsum] at this
  rw [Complex.ofReal_mul, th, this, ← mul_assoc, ← Complex.ofReal_mul, mul_one_div_cancel (sqrt_pos.2 pd.det_pos).ne']; simp
theorem th_dual (Q : Matrix (Fin n) (Fin n) ℝ) (pd : Q.PosDef) : √Q.det * th Q 0 = th Q⁻¹ 0 := by
  have := th_eq Q pd 0
  simp only [dotProduct_zero, neg_zero, ee0, mul_one, ← Complex.ofReal_tsum] at this
  exact_mod_cast this
theorem th_split (Q : Matrix (Fin n) (Fin n) ℝ) (pd : Q.PosDef) : th Q 0 = 1 + ∑' v, if v = 0 then 0 else gs Q (re v - 0) := by
  rw [th, (sumN Q pd 0).tsum_eq_add_tsum_ite 0]; simp [gs, re0]
theorem th_one (Q : Matrix (Fin n) (Fin n) ℝ) (pd : Q.PosDef) : 1 ≤ th Q 0 := by
  rw [th_split Q pd]; exact le_add_of_nonneg_right (tsum_nonneg fun v => by have := gs_pos Q (re v - 0); positivity)
/-- smoothing lemma, any lattice: ρ(L+c) det L ∈ 1 ± ρ(L*∖0) -/
theorem smoothL (Q : Matrix (Fin n) (Fin n) ℝ) (pd : Q.PosDef) (c : Fin n → ℝ) : |√Q.det * th Q c - 1| ≤ th Q⁻¹ 0 - 1 := by
  have p := th_eq Q pd c
  rw [(sumC _ _ (fun _ => (gs_pos _ _).le) (sumInv _ Q pd 0)).tsum_eq_add_tsum_ite 0] at p
  rw [th_split _ pd.inv, add_sub_cancel_left, ← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub, p]
  simp only [re0, sub_self, zero_dotProduct, neg_zero, ee0, show gs Q⁻¹ 0 = 1 by simp [gs], Complex.ofReal_one, mul_one, add_sub_cancel_left]
  refine tsum_of_norm_bounded ((sumInv _ Q pd 0).of_nonneg_of_le (fun v => by have := gs_pos Q⁻¹ (re v - 0); positivity)
    fun v => by split_ifs; exacts [(gs_pos _ _).le, le_rfl]).hasSum fun v => ?_
  split_ifs
  · simp
  · rw [norm_mul, ee_norm, mul_one, Complex.norm_real, Real.norm_of_nonneg (gs_pos _ _).le]
theorem th_le (Q : Matrix (Fin n) (Fin n) ℝ) (pd : Q.PosDef) (c : Fin n → ℝ) : √Q.det * th Q c ≤ th Q⁻¹ 0 := by
  linarith [(abs_le.1 (smoothL Q pd c)).2]
/-- a coset sum is at most the centred sum -/
theorem coset_le (Q : Matrix (Fin n) (Fin n) ℝ) (pd : Q.PosDef) (c : Fin n → ℝ) : th Q c ≤ th Q 0 :=
  le_of_mul_le_mul_left (th_dual Q pd ▸ th_le Q pd c) (sqrt_pos.2 pd.det_pos)
theorem gs_smul (Q : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) (v) : gs (t • Q) v = exp (-π * (t * (v ⬝ᵥ Q *ᵥ v))) := by
  simp [gs, smul_mulVec]
theorem qnn (Q : Matrix (Fin n) (Fin n) ℝ) (pd : Q.PosDef) (v) : 0 ≤ v ⬝ᵥ Q *ᵥ v := by
  simpa using pd.posSemidef.dotProduct_mulVec_nonneg v
theorem inv_sm (Q : Matrix (Fin n) (Fin n) ℝ) (pd : Q.PosDef) (t : ℝ) (t0 : 0 < t) : (t • Q)⁻¹ = t⁻¹ • Q⁻¹ :=
  inv_eq_right_inv (by rw [smul_mul_smul_comm, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 pd.isUnit), mul_inv_cancel₀ t0.ne', one_smul])
theorem th_mono (Q : Matrix (Fin n) (Fin n) ℝ) (pd : Q.PosDef) (t : ℝ) (t1 : 1 ≤ t) (c) : th (t • Q) c ≤ th Q c :=
  (sumN _ (pd.smul (by linarith)) c).tsum_le_tsum (fun v => by
    rw [gs_smul]; exact exp_le_exp.2 (by nlinarith [mul_nonneg pi_pos.le (mul_nonneg (sub_nonneg.2 t1) (qnn Q pd (re v - c)))])) (sumN Q pd c)
theorem scale (Q : Matrix (Fin n) (Fin n) ℝ) (pd : Q.PosDef) (t : ℝ) (t0 : 0 < t) (t1 : t ≤ 1) (c) :
    √(t^n) * th (t • Q) c ≤ th Q 0 := by
  have a := th_le _ (pd.smul t0) c
  rw [inv_sm Q pd t t0, det_smul, Fintype.card_fin, sqrt_mul (by positivity)] at a
  have b := th_mono _ pd.inv t⁻¹ ((one_le_inv₀ t0).2 t1) 0
  refine le_of_mul_le_mul_left ?_ (sqrt_pos.2 pd.det_pos)
  rw [th_dual Q pd]; linarith
open Classical in
/-- **Banaszczyk's tail**, any coset, any t in (0,1] (t = n/(2πρ) gives (c√(2πe) e^(-πc²))^n at ρ = c²n). -/
theorem tail (Q : Matrix (Fin n) (Fin n) ℝ) (pd : Q.PosDef) (t ρ : ℝ) (t0 : 0 < t) (t1 : t ≤ 1) (c) (S : (Fin n → ℤ) → Prop)
    (h : ∀ v, ¬ S v → ρ ≤ (re v - c) ⬝ᵥ Q *ᵥ (re v - c)) :
    ∑' v, (if S v then 0 else gs Q (re v - c)) ≤ exp (-π * (1 - t) * ρ) / √(t^n) * th Q 0 := by
  have s := (sumN _ (pd.smul t0) c).mul_left (exp (-π * (1 - t) * ρ))
  have le : ∀ v, (if S v then 0 else gs Q (re v - c)) ≤ exp (-π * (1 - t) * ρ) * gs (t • Q) (re v - c) := fun v => by
    split_ifs with e
    · exact (mul_pos (exp_pos _) (gs_pos _ _)).le
    · rw [gs_smul, ← exp_add]
      exact exp_le_exp.2 (by nlinarith [mul_nonneg pi_pos.le (mul_nonneg (sub_nonneg.2 t1) (sub_nonneg.2 (h v e)))])
  refine ((s.of_nonneg_of_le (fun v => by have := gs_pos Q (re v - c); positivity) le).tsum_le_tsum le s).trans ?_
  rw [tsum_mul_left, div_mul_eq_mul_div, mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
  rw [le_div_iff₀ (by positivity), mul_comm]; exact scale Q pd t t0 t1 c
/-- λ₁² ≥ ρ ⇒ ρ(L) ≤ 1/(1-β) -/
theorem lam1 (Q : Matrix (Fin n) (Fin n) ℝ) (pd : Q.PosDef) (t ρ β : ℝ) (t0 : 0 < t) (t1 : t ≤ 1)
    (h : ∀ v, v ≠ 0 → ρ ≤ re v ⬝ᵥ Q *ᵥ re v) (hβ : exp (-π * (1 - t) * ρ) / √(t^n) ≤ β) (β1 : β < 1) : th Q 0 ≤ 1 / (1 - β) := by
  have a := tail Q pd t ρ t0 t1 0 (· = 0) (by simpa using h)
  have b := th_split Q pd
  have c := mul_le_mul_of_nonneg_right hβ (zero_le_one.trans (th_one Q pd))
  rw [le_div_iff₀ (by linarith)]
  have : (∑' v, if v = 0 then 0 else gs Q (re v - 0)) ≤ _ := le_of_eq_of_le (by congr; funext v; congr) a
  linarith
end LatticeThetaSums
#print axioms LatticeThetaSums.poisson
#print axioms LatticeThetaSums.smoothL
#print axioms LatticeThetaSums.coset_le
#print axioms LatticeThetaSums.tail
#print axioms LatticeThetaSums.lam1
