import Common.Lattice
import Common.Tools.GaussVec
import Common.Tools.Ratio
/-! # Sums of Gaussian weights over the integer lattice

If `P ≤ diag(1/dᵢ²)` with each `dᵢ ≥ 1`, the sum of the weights of `P` over all integer vectors lies within the factors
`∏ (1 ± delta dᵢ)` of one number that does not depend on the centre. The proof sums out one coordinate at a time. The same
induction prices Klein's sampler. -/
noncomputable section
namespace Common.Lattice
open Finset Matrix Common.Gauss
open scoped ENNReal
variable {n : ℕ} {ι κ β : Type} [Fintype ι] [Fintype κ]

/-- The sum of the weights over all integer vectors. -/
def lattice (P : Matrix ι ι ℝ) (c : ι → ℝ) : ℝ≥0∞ :=
  ∑' z : ι → ℤ, .ofReal (Real.exp (-form P (fun i => z i - c i) / 2))
theorem lattice_eq (P : Matrix ι ι ℝ) (c : ι → ℝ) : lattice P c = ∑' z, wt P c z := rfl
/-- The factor `∏ (1 + delta wᵢ)/(1 - delta wᵢ)`. -/
def loss (w : ι → ℝ) : ℝ := ∏ i, (1 + delta (w i)) / (1 - delta (w i))

theorem form_cons {P : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hP : P.IsSymm) (h0 : P 0 0 ≠ 0) (x : ℝ) (y : Fin n → ℝ) :
    form P (Fin.cons x y) = P 0 0 * (x + (∑ j, P 0 j.succ * y j) / P 0 0) ^ 2 + form (schur P) y := by
  have hs : ∀ i : Fin n, P i.succ 0 = P 0 i.succ := fun i => hP.apply 0 i.succ
  have h1 : form (schur P) y = (∑ i, y i * ∑ j, P i.succ j.succ * y j) -
      (∑ j, P 0 j.succ * y j) * (∑ j, P 0 j.succ * y j) / P 0 0 := by
    unfold form
    rw [sum_mul_sum]
    simp only [dotProduct, mulVec, schur, hs, sum_div, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  have h2 : ∑ i, y i * (P 0 i.succ * x + ∑ j, P i.succ j.succ * y j) =
      (∑ j, P 0 j.succ * y j) * x + ∑ i, y i * ∑ j, P i.succ j.succ * y j := by
    rw [sum_mul, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [h1]
  unfold form
  simp only [dotProduct, mulVec, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, hs]
  rw [h2]
  field_simp
  ring

theorem lattice_succ {P : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hP : P.IsSymm) (h0 : 0 < P 0 0) (c : Fin (n + 1) → ℝ) :
    ∃ u : (Fin n → ℤ) → ℝ, lattice P c = ∑' y : Fin n → ℤ, .ofReal (theta (√(P 0 0))⁻¹ (u y)) * .ofReal (Real.exp
      (-form (schur P) (fun i => y i - c i.succ) / 2)) := by
  refine ⟨fun y => c 0 - (∑ j, P 0 j.succ * (y j - c j.succ)) / P 0 0, ?_⟩
  have hs : (√(P 0 0))⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_pos.mpr h0).ne'
  rw [lattice, ← (Fin.consEquiv fun _ : Fin (n + 1) => ℤ).tsum_eq, ENNReal.tsum_prod', ENNReal.tsum_comm]
  refine tsum_congr fun y => ?_
  rw [← tsum_weights hs, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun x => ?_
  have he : (fun i => (((Fin.consEquiv fun _ : Fin (n + 1) => ℤ) (x, y) i : ℤ) : ℝ) - c i) =
      (Fin.cons (x - c 0) fun i => y i - c i.succ : Fin (n + 1) → ℝ) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [Fin.consEquiv]
  rw [he, form_cons hP h0.ne', ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, inv_pow, Real.sq_sqrt h0.le]
  congr 2
  field_simp
  ring

/-- For `P` positive definite with `P ≤ diag(1/dᵢ²)` and each `dᵢ ≥ 1`, the lattice sum lies between
`K ∏ (1 - delta dᵢ)` and `K ∏ (1 + delta dᵢ)`, for one `K > 0` and every centre. -/
theorem lattice_near_fin : ∀ (n : ℕ) (P : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ), PD P → Below P d → (∀ i, 1 ≤ d i) →
    ∃ K : ℝ, 0 < K ∧ ∀ c, .ofReal (K * ∏ i, (1 - delta (d i))) ≤ lattice P c ∧
      lattice P c ≤ .ofReal (K * ∏ i, (1 + delta (d i)))
  | 0, P, d, _, _, _ => ⟨1, one_pos, fun c => by simp [lattice, form, dotProduct]⟩
  | n + 1, P, d, hP, hB, hd => by
    have he : form P (Fin.cons 1 0) = P 0 0 := by
      simp [form, dotProduct, mulVec, Fin.sum_univ_succ]
    have h0 : 0 < P 0 0 := he ▸ hP.pos _ fun h => one_ne_zero (congrFun h 0)
    have h1 : P 0 0 ≤ 1 / d 0 ^ 2 := by
      have := hB (Fin.cons 1 0)
      rw [he] at this
      simpa [Fin.sum_univ_succ] using this
    have hd0 : 0 < d 0 := lt_of_lt_of_le one_pos (hd 0)
    have hq : 0 < √(P 0 0) := Real.sqrt_pos.mpr h0
    have hrs : d 0 ≤ (√(P 0 0))⁻¹ := by
      rw [le_inv_comm₀ hd0 hq, ← sq_le_sq₀ hq.le (by positivity), Real.sq_sqrt h0.le, inv_pow]
      simpa [one_div] using h1
    obtain ⟨K, hK0, hK⟩ := lattice_near_fin n (schur P) (fun i => d i.succ)
      ⟨IsSymm.ext fun i j => by rw [schur, schur, hP.symm.apply i.succ j.succ, hP.symm.apply 0 j.succ,
          hP.symm.apply i.succ 0, mul_comm],
        fun y hy => by
          have := hP.pos (Fin.cons (-((∑ j, P 0 j.succ * y j) / P 0 0)) y)
            fun h => hy (funext fun i => congrFun h i.succ)
          simpa [form_cons hP.symm h0.ne'] using this⟩
      (fun y => by
        have := hB (Fin.cons 0 y)
        rw [form_cons hP.symm h0.ne'] at this
        have h3 : 0 ≤ P 0 0 * (0 + (∑ j, P 0 j.succ * y j) / P 0 0) ^ 2 := by positivity
        simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ] at this
        have h4 : (0 : ℝ) ^ 2 / d 0 ^ 2 = 0 := by simp
        linarith)
      (fun i => hd i.succ)
    have hdl : 0 ≤ 1 - delta (d 0) := by linarith [delta_lt_one (hd 0)]
    have hw : 0 < (√(P 0 0))⁻¹ * √(2 * Real.pi) := by positivity
    refine ⟨(√(P 0 0))⁻¹ * √(2 * Real.pi) * K, by positivity, fun c => ?_⟩
    obtain ⟨u, hu⟩ := lattice_succ hP.symm h0 c
    have ht := fun y => theta_mem (lt_of_lt_of_le one_pos (hd 0)) hrs (u y)
    have hlo : 0 ≤ ∏ i : Fin n, (1 - delta (d i.succ)) :=
      prod_nonneg fun i _ => by linarith [delta_lt_one (hd i.succ)]
    have hhi : 0 ≤ ∏ i : Fin n, (1 + delta (d i.succ)) :=
      prod_nonneg fun i _ => by linarith [delta_nonneg (d i.succ)]
    have key : ∀ (e : ℝ) (E : ℝ), 0 ≤ e → 0 ≤ E →
        ENNReal.ofReal ((√(P 0 0))⁻¹ * √(2 * Real.pi) * K * (e * E)) =
          .ofReal ((√(P 0 0))⁻¹ * √(2 * Real.pi) * e) * .ofReal (K * E) := fun e E he hE => by
      rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ, key _ _ hdl hlo, key _ _ (by linarith [delta_nonneg (d 0)]) hhi, hu]
    constructor
    · refine (mul_le_mul' le_rfl (hK fun i => c i.succ).1).trans ?_
      rw [lattice, ← ENNReal.tsum_mul_left]
      exact ENNReal.tsum_le_tsum fun y => mul_le_mul' (ENNReal.ofReal_le_ofReal (ht y).1) le_rfl
    · refine le_trans ?_ (mul_le_mul' le_rfl (hK fun i => c i.succ).2)
      rw [lattice, ← ENNReal.tsum_mul_left]
      exact ENNReal.tsum_le_tsum fun y => mul_le_mul' (ENNReal.ofReal_le_ofReal (ht y).2) le_rfl

theorem form_equiv (e : κ ≃ ι) (P : Matrix ι ι ℝ) (x : ι → ℝ) : form (P.submatrix e e) (x ∘ e) = form P x := by
  unfold form
  rw [submatrix_mulVec_equiv, comp_equiv_dotProduct_comp_equiv, Function.comp_assoc, e.self_comp_symm, Function.comp_id]
omit [Fintype ι] [Fintype κ] in
theorem comp_symm_comp (e : κ ≃ ι) {γ : Type} (x : κ → γ) : x = (x ∘ e.symm) ∘ e := by
  rw [Function.comp_assoc, e.symm_comp_self, Function.comp_id]
theorem PD.submatrix {P : Matrix ι ι ℝ} (hP : PD P) (e : κ ≃ ι) : PD (P.submatrix e e) :=
  ⟨hP.symm.submatrix e, fun x h => by
    rw [comp_symm_comp e x, form_equiv]; exact hP.pos _ fun h' => h (by rw [comp_symm_comp e x, h']; rfl)⟩
theorem Below.submatrix {P : Matrix ι ι ℝ} {d : ι → ℝ} (hB : Below P d) (e : κ ≃ ι) :
    Below (P.submatrix e e) (d ∘ e) := fun x => by
  rw [comp_symm_comp e x, form_equiv]
  exact (hB _).trans_eq (e.sum_comp fun i => (x ∘ e.symm) i ^ 2 / d i ^ 2).symm
theorem wt_equiv (e : κ ≃ ι) (P : Matrix ι ι ℝ) (c : ι → ℝ) (z : ι → ℤ) :
    wt (P.submatrix e e) (c ∘ e) (z ∘ e) = wt P c z := by
  unfold wt; rw [← form_equiv e P]; rfl
theorem lattice_equiv (e : κ ≃ ι) (P : Matrix ι ι ℝ) (c : ι → ℝ) : lattice (P.submatrix e e) (c ∘ e) = lattice P c := by
  rw [lattice_eq, lattice_eq, ← (e.symm.arrowCongr (Equiv.refl ℤ)).tsum_eq]
  exact tsum_congr fun z => wt_equiv e P c z

/-- The conditions of the estimate. -/
structure Good (P : Matrix ι ι ℝ) (d : ι → ℝ) : Prop where
  pd : PD P
  below : Below P d
  one : ∀ i, 1 ≤ d i

/-- The sum lies between `K ∏ (1 - delta dᵢ)` and `K ∏ (1 + delta dᵢ)`, for one `K > 0` and every centre. -/
theorem lattice_near {P : Matrix ι ι ℝ} {d : ι → ℝ} (hG : Good P d) :
    ∃ K : ℝ, 0 < K ∧ ∀ c, .ofReal (K * ∏ i, (1 - delta (d i))) ≤ lattice P c ∧
      lattice P c ≤ .ofReal (K * ∏ i, (1 + delta (d i))) := by
  let e := (Fintype.equivFin ι).symm
  obtain ⟨K, hK, h⟩ := lattice_near_fin _ (P.submatrix e e) (d ∘ e) (hG.pd.submatrix e) (hG.below.submatrix e)
    fun i => hG.one _
  refine ⟨K, hK, fun c => ?_⟩
  rw [← lattice_equiv e, ← e.prod_comp fun i => 1 - delta (d i), ← e.prod_comp fun i => 1 + delta (d i)]
  exact h _

theorem one_sub_delta_pos {a : ℝ} (h : 1 ≤ a) : 0 < 1 - delta a := by linarith [delta_lt_one h]
theorem one_add_delta_pos (a : ℝ) : 0 < 1 + delta a := by linarith [delta_nonneg a]
theorem loss_pos {w : ι → ℝ} (hw : ∀ i, 1 ≤ w i) : 0 < loss w :=
  prod_pos fun i _ => div_pos (one_add_delta_pos _) (one_sub_delta_pos (hw i))

/-- The same estimate as two numbers whose ratio is `loss d`. -/
theorem lattice_band {P : Matrix ι ι ℝ} {d : ι → ℝ} (hG : Good P d) : ∃ lo hi : ℝ≥0∞, lo ≠ 0 ∧ hi ≠ 0 ∧ hi ≠ ⊤ ∧
    .ofReal (loss d) * lo = hi ∧ ∀ c, lo ≤ lattice P c ∧ lattice P c ≤ hi := by
  obtain ⟨K, hK, h⟩ := lattice_near hG
  refine ⟨_, _, (ENNReal.ofReal_pos.mpr (mul_pos hK (prod_pos fun i _ => one_sub_delta_pos (hG.one i)))).ne',
    (ENNReal.ofReal_pos.mpr (mul_pos hK (prod_pos fun i _ => one_add_delta_pos _))).ne', ENNReal.ofReal_ne_top, ?_, h⟩
  rw [← ENNReal.ofReal_mul (loss_pos hG.one).le, loss, mul_left_comm, ← prod_mul_distrib]
  congr 2
  exact prod_congr rfl fun i _ => div_mul_cancel₀ _ (one_sub_delta_pos (hG.one i)).ne'

theorem lattice_ne_zero (P : Matrix ι ι ℝ) (c : ι → ℝ) : lattice P c ≠ 0 := by
  have h : wt P c 0 ≤ ∑' z, wt P c z := ENNReal.le_tsum 0
  exact (lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (Real.exp_pos _)) h).ne'
theorem Good.finite {P : Matrix ι ι ℝ} {d : ι → ℝ} (hG : Good P d) (c : ι → ℝ) : lattice P c ≠ ⊤ := by
  obtain ⟨lo, hi, -, -, ht, -, h⟩ := lattice_band hG
  exact ne_top_of_le_ne_top ht (h c).2
theorem gaussMat_apply {P : Matrix ι ι ℝ} {c : ι → ℝ} (hf : lattice P c ≠ ⊤) (z : ι → ℤ) :
    gaussMat P c z = wt P c z / lattice P c := by
  have h : tsum (wt P c) ≠ 0 ∧ tsum (wt P c) ≠ ⊤ := ⟨lattice_ne_zero P c, hf⟩
  rw [gaussMat, dif_pos h, PMF.normalize_apply, div_eq_mul_inv]; rfl

theorem map_comp_equiv (p : PMF (κ → β)) (e : ι ≃ κ) (x : ι → β) : (p.map (· ∘ e)) x = p (x ∘ e.symm) := by
  classical
  rw [PMF.map_apply, tsum_eq_single (x ∘ e.symm), if_pos (comp_symm_comp e x)]
  intro y hy
  exact if_neg fun h => hy (by rw [h, Function.comp_assoc, e.self_comp_symm, Function.comp_id])
theorem _root_.Common.indep_apply (p : ι → PMF β) (x : ι → β) : indep p x = ∏ i, p i (x i) := by
  rw [indep, map_comp_equiv, each_eq]
  exact (Fintype.equivFin ι).symm.prod_comp fun i => p i (x i)

end Common.Lattice
