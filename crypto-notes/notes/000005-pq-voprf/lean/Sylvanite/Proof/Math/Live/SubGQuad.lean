import Sylvanite.Proof.Math.Live.SubG
import Sylvanite.Proof.Math.Live.SubGNum
import Sylvanite.Proof.Math.Renyi.Bin1Mgf
import Sylvanite.Proof.Math.Privacy.Lemma1
/-! Tails of quadratic forms in sub-Gaussian vectors. -/
open Matrix Finset ENNReal MeasureTheory
namespace Sylvanite.Live
open Privacy

variable {α ι κ : Type} [Fintype ι] [Fintype κ] {p : PMF α}

theorem lintegral_exp_quad {a : ℝ} (ha : 0 < a) (b : ℝ) :
    ∫⁻ g : ℝ, ENNReal.ofReal (Real.exp (-a * g ^ 2 + 2 * b * g))
      = ENNReal.ofReal (√(Real.pi / a) * Real.exp (b ^ 2 / a)) := by
  have e (g : ℝ) : Real.exp (-a * g ^ 2 + 2 * b * g)
      = Real.exp (-a * (g - b / a) ^ 2) * Real.exp (b ^ 2 / a) := by
    rw [← Real.exp_add]; congr 1; field_simp; ring
  simp only [e]
  rw [← ofReal_integral_eq_lintegral_ofReal
    (((integrable_exp_neg_mul_sq ha).comp_sub_right _).mul_const _)
    (Filter.Eventually.of_forall fun g => by positivity), integral_mul_const,
    integral_sub_right_eq_self (fun g : ℝ => Real.exp (-a * g ^ 2)), integral_gaussian]

theorem ex_lintegral_le (p : PMF α) {f : α → ℝ → ℝ≥0∞} (hf : ∀ a, Measurable (f a)) :
    (Ex p fun a => ∫⁻ g, f a g) ≤ ∫⁻ g, Ex p fun a => f a g := by
  rw [Ex, ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun s => ?_
  simp only [← lintegral_const_mul _ (hf _)]
  rw [← lintegral_finsetSum _ fun a _ => (hf a).const_mul _]
  exact lintegral_mono fun g => ENNReal.sum_le_tsum s

/-- The factor that one coordinate contributes. -/
noncomputable def quadFactor (l m c : ℝ) : ℝ :=
  (√(1 - 2 * l * m))⁻¹ * Real.exp (l * c ^ 2 / (1 - 2 * l * m))

theorem ex_sq_le {A : α → ℝ≥0∞} {y : α → ℝ} {K : ℝ≥0∞} {m l : ℝ} (c : ℝ) (hl : 0 ≤ l)
    (hm : 2 * l * m < 1)
    (h : ∀ θ, (Ex p fun a => A a * ENNReal.ofReal (Real.exp (θ * y a)))
      ≤ K * ENNReal.ofReal (Real.exp (m * θ ^ 2 / 2))) :
    (Ex p fun a => A a * ENNReal.ofReal (Real.exp (l * (y a + c) ^ 2)))
      ≤ K * ENNReal.ofReal (quadFactor l m c) := by
  have hπ : 0 < √Real.pi := Real.sqrt_pos.2 Real.pi_pos
  have ha : 0 < 1 - 2 * l * m := by linarith
  refine (ENNReal.mul_le_mul_iff_left (ENNReal.ofReal_pos.2 hπ).ne' ENNReal.ofReal_ne_top).1 ?_
  rw [← ex_mul_const]
  calc _ = Ex p fun a => ∫⁻ g : ℝ, A a * ENNReal.ofReal (Real.exp (2 * √l * g * y a)) *
          ENNReal.ofReal (Real.exp (-1 * g ^ 2 + 2 * (√l * c) * g)) := by
        congr 1; funext a
        have e (g : ℝ) : A a * ENNReal.ofReal (Real.exp (2 * √l * g * y a)) *
            ENNReal.ofReal (Real.exp (-1 * g ^ 2 + 2 * (√l * c) * g))
            = A a * ENNReal.ofReal (Real.exp (-1 * g ^ 2 + 2 * (√l * (y a + c)) * g)) := by
          rw [mul_assoc, ← ofReal_exp_add]; congr 3; ring
        simp only [e]
        rw [lintegral_const_mul _ (by fun_prop), lintegral_exp_quad one_pos, mul_assoc,
          ← ENNReal.ofReal_mul (Real.exp_pos _).le, div_one, div_one, mul_pow, Real.sq_sqrt hl,
          mul_comm √Real.pi]
    _ ≤ _ := ex_lintegral_le p fun a => by fun_prop
    _ ≤ ∫⁻ g : ℝ, K * ENNReal.ofReal (Real.exp (-(1 - 2 * l * m) * g ^ 2 + 2 * (√l * c) * g)) := by
        refine lintegral_mono fun g => ?_
        rw [ex_mul_const]
        refine (mul_le_mul_left (h _) _).trans_eq ?_
        rw [mul_assoc, ← ofReal_exp_add, mul_pow, mul_pow, Real.sq_sqrt hl]; congr 3; ring
    _ = _ := by
        rw [lintegral_const_mul _ (by fun_prop), lintegral_exp_quad ha, mul_assoc K,
          ← ENNReal.ofReal_mul (by unfold quadFactor; positivity), mul_pow, Real.sq_sqrt hl,
          Real.sqrt_div Real.pi_pos.le, quadFactor]
        congr 2; ring

/-- Coordinates with a diagonal bound on the joint generating function. -/
theorem ex_sq_sum_le {Y : α → κ → ℝ} {m : κ → ℝ} {l : ℝ} (c : κ → ℝ) (hl : 0 ≤ l)
    (hm : ∀ j, 2 * l * m j < 1)
    (h : ∀ θ : κ → ℝ, (Ex p fun a => ENNReal.ofReal (Real.exp (∑ j, θ j * Y a j)))
      ≤ ENNReal.ofReal (Real.exp (∑ j, m j * θ j ^ 2 / 2))) :
    (Ex p fun a => ENNReal.ofReal (Real.exp (∑ j, l * (Y a j + c j) ^ 2)))
      ≤ ∏ j, ENNReal.ofReal (quadFactor l (m j) (c j)) := by
  classical
  suffices H : ∀ (S : Finset κ) (θ : κ → ℝ), (Ex p fun a => ENNReal.ofReal (Real.exp
      (∑ j ∈ S, l * (Y a j + c j) ^ 2 + ∑ j ∈ Sᶜ, θ j * Y a j)))
      ≤ (∏ j ∈ S, ENNReal.ofReal (quadFactor l (m j) (c j))) *
        ENNReal.ofReal (Real.exp (∑ j ∈ Sᶜ, m j * θ j ^ 2 / 2)) by simpa using H univ 0
  intro S
  induction S using Finset.induction_on with
  | empty => simpa using h
  | insert i S hi ih =>
    intro θ
    have hc : Sᶜ = insert i (insert i S)ᶜ := by
      ext j; by_cases hj : j = i <;> simp [hj, hi]
    have hi' : i ∉ (insert i S)ᶜ := by simp
    have hup (t : ℝ) (F : κ → ℝ → ℝ) : ∑ j ∈ (insert i S)ᶜ, F j (Function.update θ i t j)
        = ∑ j ∈ (insert i S)ᶜ, F j (θ j) :=
      sum_congr rfl fun j hj => by rw [Function.update_of_ne (by rintro rfl; exact hi' hj)]
    have := ex_sq_le (p := p) (y := fun a => Y a i) (m := m i)
      (A := fun a => ENNReal.ofReal (Real.exp
        (∑ j ∈ S, l * (Y a j + c j) ^ 2 + ∑ j ∈ (insert i S)ᶜ, θ j * Y a j)))
      (K := (∏ j ∈ S, ENNReal.ofReal (quadFactor l (m j) (c j))) *
        ENNReal.ofReal (Real.exp (∑ j ∈ (insert i S)ᶜ, m j * θ j ^ 2 / 2))) (c i) hl (hm i)
      fun t => by
        have := ih (Function.update θ i t)
        rw [hc] at this
        simp only [sum_insert hi', Function.update_self, fun a => hup t fun j x => x * Y a j,
          hup t fun j x => m j * x ^ 2 / 2] at this
        rw [mul_assoc, ← ofReal_exp_add, add_comm (∑ j ∈ _, _)]
        refine le_of_eq_of_le ?_ this
        congr 1; funext a; rw [← ofReal_exp_add]; congr 2; ring
    rw [prod_insert hi]
    refine le_of_eq_of_le ?_ (this.trans_eq (by ring))
    congr 1; funext a; rw [← ofReal_exp_add, sum_insert hi]; congr 2; ring

/-- An orthogonal change of rows makes the rows of `B` orthogonal. -/
theorem exists_rows_orth [DecidableEq κ] (B : Matrix κ ι ℝ) : ∃ (W : Matrix κ κ ℝ) (μ : κ → ℝ),
    Wᵀ * W = 1 ∧ (W * B) * (W * B)ᵀ = diagonal μ := by
  have hH : (B * Bᵀ).IsHermitian := by simpa using isHermitian_mul_conjTranspose_self B
  set b := hH.eigenvectorBasis
  have hbb : ∀ i j, (b i : κ → ℝ) ⬝ᵥ (b j : κ → ℝ) = if i = j then 1 else 0 := fun i j => by
    rw [← orthonormal_iff_ite.1 b.orthonormal i j, PiLp.inner_apply]
    simp [dotProduct, mul_comm]
  refine ⟨Matrix.of fun i => (b i : κ → ℝ), hH.eigenvalues, mul_eq_one_comm.1 ?_, ?_⟩
  · ext i j; simpa [mul_apply, one_apply, dotProduct] using hbb i j
  · ext i j
    have e : (b i : κ → ℝ) ⬝ᵥ ((B * Bᵀ) *ᵥ (b j : κ → ℝ)) = diagonal hH.eigenvalues i j := by
      rw [hH.mulVec_eigenvectorBasis j, dotProduct_smul, hbb, diagonal_apply]
      split_ifs with h <;> simp [h]
    rw [← e, transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc B]
    simp [mul_apply, dotProduct, mulVec]

theorem sum_sq_mulVec_orth [DecidableEq κ] {W : Matrix κ κ ℝ} (h : Wᵀ * W = 1) (x : κ → ℝ) :
    ∑ j, (W *ᵥ x) j ^ 2 = ∑ j, x j ^ 2 := by
  rw [← dot_self_eq, ← dot_self_eq, dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, h,
    one_mulVec]

/-- Chernoff's bound with the squared singular values `μ` of `B` and the rotated shift `d`. -/
theorem quad_core {X : α → ι → ℝ} {v : ℝ} (h : SubG p X v) (hv : 0 < v) (B : Matrix κ ι ℝ)
    (c : κ → ℝ) {s u : ℝ} (T : ℝ) (hs : 0 < s) (h0 : 0 ≤ u) (h1 : u < 1)
    (hop : ∀ x, ∑ i, (B *ᵥ x) i ^ 2 ≤ s * ∑ j, x j ^ 2) :
    ∃ μ d : κ → ℝ, (∀ j, 0 ≤ μ j ∧ μ j ≤ s) ∧ ∑ j, μ j = ∑ i, ∑ j, B i j ^ 2 ∧
      ∑ j, μ j ^ 2 = ∑ j, ∑ k, (Bᵀ * B) j k ^ 2 ∧ ∑ j, d j ^ 2 = ∑ i, c i ^ 2 ∧
      Pr p (fun a => T < ∑ i, ((B *ᵥ X a) i + c i) ^ 2) ≤ ENNReal.ofReal
        ((∏ j, quadFactor (u / (2 * v * s)) (v * μ j) (d j)) * Real.exp (-(u / (2 * v * s) * T))) := by
  classical
  obtain ⟨W, μ, hW, hC⟩ := exists_rows_orth B
  set C := W * B with hCdef
  have hrow (j) : C j ⬝ᵥ C j = μ j := by
    simpa [mul_apply, dotProduct] using congrFun (congrFun hC j) j
  have hμ (j) : 0 ≤ μ j ∧ μ j ≤ s := by
    have h0 : 0 ≤ μ j := hrow j ▸ dot_self_nonneg _
    refine ⟨h0, ?_⟩
    have e := hop (C j)
    rw [← sum_sq_mulVec_orth hW, mulVec_mulVec, ← dot_self_eq (C j), hrow] at e
    have e2 : μ j ^ 2 ≤ ∑ i, (C *ᵥ C j) i ^ 2 :=
      le_of_eq_of_le (by rw [← hrow]; rfl)
        (single_le_sum (f := fun i => (C *ᵥ C j) i ^ 2) (fun _ _ => sq_nonneg _) (mem_univ j))
    by_contra hc
    nlinarith [not_le.1 hc]
  have hCC : Cᵀ * C = Bᵀ * B := by
    rw [hCdef, transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Wᵀ, hW, Matrix.one_mul]
  have hl : 0 ≤ u / (2 * v * s) := by positivity
  refine ⟨μ, W *ᵥ c, hμ, ?_, ?_, sum_sq_mulVec_orth hW c, ?_⟩
  · have := trace_mul_comm C Cᵀ
    rw [hC, hCC, trace_diagonal] at this
    rw [this, sum_comm]; simp [trace, mul_apply, sq]
  · have : trace (C * Cᵀ * (C * Cᵀ)) = trace (Cᵀ * C * (Cᵀ * C)) := by
      rw [Matrix.mul_assoc, trace_mul_comm]; simp only [Matrix.mul_assoc]
    rw [hC, hCC, diagonal_mul_diagonal, trace_diagonal] at this
    simp only [sq]
    rw [this, trace]
    refine sum_congr rfl fun j _ => ?_
    rw [diag_apply, mul_apply]
    refine sum_congr rfl fun k _ => ?_
    simp [mul_apply, mul_comm]
  · have key := ex_sq_sum_le (p := p) (Y := fun a => C *ᵥ X a) (m := fun j => v * μ j)
      (W *ᵥ c) hl (fun j => by
        have : 2 * (u / (2 * v * s)) * (v * μ j) = u * (μ j / s) := by field_simp
        rw [this]
        exact (mul_le_of_le_one_right h0 ((div_le_one hs).2 (hμ j).2)).trans_lt h1)
      fun θ => by
        have := h (θ ᵥ* C)
        rw [← dotProduct_mulVec θ C (θ ᵥ* C), ← mulVec_transpose, mulVec_mulVec, hC] at this
        simp only [mulVec_transpose, ← dotProduct_mulVec] at this
        refine this.trans_eq ?_
        congr 2
        simp only [dotProduct, mulVec_diagonal, mul_sum, Finset.sum_div]
        exact sum_congr rfl fun j _ => by ring
    refine (pr_le_ex_exp p _ (fun a => ∑ j, u / (2 * v * s) * ((C *ᵥ X a) j + (W *ᵥ c) j) ^ 2
      + -(u / (2 * v * s) * T)) fun a ha => ?_).trans ?_
    · have e := sum_sq_mulVec_orth hW (B *ᵥ X a + c)
      rw [mulVec_add, mulVec_mulVec] at e
      simp only [Pi.add_apply] at e
      rw [← mul_sum, e]
      nlinarith [mul_le_mul_of_nonneg_left ha.le hl]
    · simp only [ofReal_exp_add, ex_mul_const]
      rw [ENNReal.ofReal_mul' (Real.exp_pos _).le,
        ENNReal.ofReal_prod_of_nonneg fun j _ => by unfold quadFactor; positivity]
      exact mul_le_mul_left key _

theorem quadFactor_le {v s u μ d L : ℝ} (hv : 0 < v) (hs : 0 < s) (h0 : 0 ≤ u) (h1 : u < 1)
    (hμ : μ ≤ s) (hL : Real.exp (-L) ≤ 1 - u * (μ / s)) :
    quadFactor (u / (2 * v * s)) (v * μ) d
      ≤ Real.exp (L / 2 + u / (2 * v * s) / (1 - u) * d ^ 2) := by
  have e : 2 * (u / (2 * v * s)) * (v * μ) = u * (μ / s) := by field_simp
  have hx : u * (μ / s) ≤ u := mul_le_of_le_one_right h0 ((div_le_one hs).2 hμ)
  have hu : 0 < 1 - u := by linarith
  rw [quadFactor, e, Real.exp_add]
  gcongr
  · rw [inv_le_comm₀ (Real.sqrt_pos.2 (by linarith)) (Real.exp_pos _), ← Real.exp_neg]
    refine Real.le_sqrt_of_sq_le (le_of_eq_of_le ?_ hL)
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  · rw [div_mul_eq_mul_div (u / (2 * v * s))]; gcongr

theorem quadTail : QuadTail := by
  intro α ι κ _ _ p X v h hv B c s C u n T hs h0 h1 hop hF hC
  obtain ⟨μ, d, hμ, e1, -, e3, hp⟩ := quad_core h hv B c T hs h0 h1 hop
  have hu : 0 < 1 - u := by linarith
  have hL : 0 ≤ -Real.log (1 - u) := neg_nonneg.2 (Real.log_nonpos hu.le (by linarith))
  refine hp.trans (ENNReal.ofReal_le_ofReal ?_)
  calc _ ≤ (∏ j, Real.exp (μ j / s * -Real.log (1 - u) / 2 + u / (2 * v * s) / (1 - u) * d j ^ 2))
          * Real.exp (-(u / (2 * v * s) * T)) := by
        gcongr with j
        · exact fun j _ => by unfold quadFactor; positivity
        refine quadFactor_le hv hs h0 h1 (hμ j).2 ?_
        have t0 : 0 ≤ μ j / s := div_nonneg (hμ j).1 hs.le
        have t1 : μ j / s ≤ 1 := (div_le_one hs).2 (hμ j).2
        have := convexOn_exp.2 (Set.mem_univ (Real.log (1 - u))) (Set.mem_univ 0) t0
          (sub_nonneg.2 t1) (by ring)
        simp only [smul_eq_mul, mul_zero, add_zero, Real.exp_zero, Real.exp_log hu] at this
        rw [mul_neg, neg_neg]; linarith
    _ ≤ _ := by
        rw [← Real.exp_log hu, ← Real.exp_neg, ← Real.exp_nat_mul, Real.exp_log hu,
          ← Real.exp_sum, ← Real.exp_add, ← Real.exp_add, sum_add_distrib, ← mul_sum, ← Finset.sum_div,
          ← sum_mul, ← Finset.sum_div, e1, e3]
        refine Real.exp_le_exp.2 ?_
        have a1 : (∑ i, ∑ j, B i j ^ 2) / s ≤ 2 * n := by rw [div_le_iff₀ hs]; linarith
        have a2 := mul_le_mul_of_nonneg_right a1 hL
        have a3 := mul_le_mul_of_nonneg_left hC (show 0 ≤ u / (2 * v * s) / (1 - u) by positivity)
        have a4 : u / (2 * v * s) / (1 - u) * C = u / (2 * v * s) * (C / (1 - u)) := by ring
        linarith [mul_sub (u / (2 * v * s)) (C / (1 - u)) T]

theorem exp_neg_le_one_sub {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) :
    Real.exp (-(x + x ^ 2 / (2 * (1 - x)))) ≤ 1 - x := by
  have hu : 0 < 1 - x := by linarith
  have hy : 0 < (1 - x)⁻¹ := inv_pos.2 hu
  have h := Real.self_le_sinh_iff.2 (Real.log_nonneg ((one_le_inv₀ hu).2 (by linarith)))
  rw [Real.sinh_log hy, Real.log_inv] at h
  rw [← Real.exp_log hu, Real.exp_le_exp, Real.exp_log hu]
  have : ((1 - x)⁻¹ - (1 - x)⁻¹⁻¹) / 2 = x + x ^ 2 / (2 * (1 - x)) := by field_simp; ring
  linarith

theorem quadTailV : QuadTailV := by
  intro α ι κ _ _ p X v h hv B c s F V C u T hs h0 h1 hop hF hV hC
  obtain ⟨μ, d, hμ, e1, e2, e3, hp⟩ := quad_core h hv B c T hs h0 h1 hop
  have hu : 0 < 1 - u := by linarith
  refine hp.trans (ENNReal.ofReal_le_ofReal ?_)
  calc _ ≤ (∏ j, Real.exp ((u / s * μ j + (u / s) ^ 2 / (2 * (1 - u)) * μ j ^ 2) / 2
            + u / (2 * v * s) / (1 - u) * d j ^ 2)) * Real.exp (-(u / (2 * v * s) * T)) := by
        gcongr with j
        · exact fun j _ => by unfold quadFactor; positivity
        refine quadFactor_le hv hs h0 h1 (hμ j).2 ?_
        have t0 : 0 ≤ u * (μ j / s) := mul_nonneg h0 (div_nonneg (hμ j).1 hs.le)
        have t1 : u * (μ j / s) ≤ u := mul_le_of_le_one_right h0 ((div_le_one hs).2 (hμ j).2)
        refine le_trans (Real.exp_le_exp.2 (neg_le_neg ?_)) (exp_neg_le_one_sub t0 (by linarith))
        have : (u * (μ j / s)) ^ 2 / (2 * (1 - u * (μ j / s))) ≤ (u * (μ j / s)) ^ 2 / (2 * (1 - u)) := by
          gcongr
        refine (add_le_add_right this _).trans_eq (by ring)
    _ ≤ _ := by
        rw [← Real.exp_sum, ← Real.exp_add, sum_add_distrib, ← mul_sum, ← Finset.sum_div,
          sum_add_distrib, ← mul_sum, ← mul_sum, e1, e2, e3]
        refine Real.exp_le_exp.2 ?_
        have a1 := mul_le_mul_of_nonneg_left hF (show 0 ≤ u / s by positivity)
        have a2 := mul_le_mul_of_nonneg_left hV (show 0 ≤ (u / s) ^ 2 / (2 * (1 - u)) by positivity)
        have a3 := mul_le_mul_of_nonneg_left hC (show 0 ≤ u / (2 * v * s) / (1 - u) by positivity)
        have a4 : u / (2 * v * s) * (v * F + C / (1 - u) - T) + (u / (2 * s)) ^ 2 * V / (1 - u)
            = (u / s * F + (u / s) ^ 2 / (2 * (1 - u)) * V) / 2 + u / (2 * v * s) / (1 - u) * C
              + -(u / (2 * v * s) * T) := by field_simp; ring
        linarith

end Sylvanite.Live
