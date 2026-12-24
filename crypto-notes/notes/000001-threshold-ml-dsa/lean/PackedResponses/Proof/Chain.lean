import Common.Tools.Renyi
import PackedResponses.Proof.Theta
/-! # Gaussian weights in triangular form

Each coordinate has a width of its own and a centre that reads the earlier coordinates alone. Sums over classes then follow one
coordinate at a time, and each positive definite matrix gives weights of this form. -/
noncomputable section
namespace PackedResponses.Proof
open Real Finset Matrix Common Common.Gauss
open scoped ENNReal
variable {n : ℕ} {κ : Type} [DecidableEq κ]

def tri (s : Fin n → ℝ) (u : Fin n → (Fin n → ℤ) → ℝ) (y : Fin n → ℤ) : ℝ≥0∞ := ∏ i, .ofReal (rho (s i) (y i - u i y))
def Causal (u : Fin n → (Fin n → ℤ) → ℝ) : Prop := ∀ i y y', (∀ j < i, y j = y' j) → u i y = u i y'
/-- The weight of the vectors in the class m. -/
def mass (c : Fin n → ℤ → κ) (s : Fin n → ℝ) (u : Fin n → (Fin n → ℤ) → ℝ) (m : Fin n → κ) : ℝ≥0∞ :=
  ∑' y : Fin n → ℤ, if ∀ i, c i (y i) = m i then tri s u y else 0
def tail (u : Fin (n + 1) → (Fin (n + 1) → ℤ) → ℝ) (x : ℤ) (i : Fin n) (y : Fin n → ℤ) : ℝ := u i.succ (Fin.cons x y)
theorem Causal.tail {u : Fin (n + 1) → (Fin (n + 1) → ℤ) → ℝ} (h : Causal u) (x : ℤ) : Causal (tail u x) := fun i y y' e =>
  h _ _ _ fun j hj => by
    cases j using Fin.cases with
    | zero => rfl
    | succ j => exact e j (Fin.succ_lt_succ_iff.1 hj)
theorem mass_zero (c : Fin 0 → ℤ → κ) (s u m) : mass c s u m = 1 := by simp [mass, tri]
theorem mass_succ (c : Fin (n + 1) → ℤ → κ) (s) {u} (h : Causal u) (m) : mass c s u m = ∑' x : ℤ,
    (if c 0 x = m 0 then .ofReal (rho (s 0) (x - u 0 0)) else 0) * mass (Fin.tail c) (Fin.tail s) (tail u x) (Fin.tail m) := by
  rw [mass, ← (Fin.consEquiv fun _ => ℤ).tsum_eq, ENNReal.tsum_prod']
  refine tsum_congr fun x => ?_
  rw [mass, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun y => ?_
  have e : u 0 (Fin.cons x y) = u 0 0 := h _ _ _ fun j hj => absurd hj (Fin.not_lt_zero j)
  show (if ∀ i, c i ((Fin.cons x y : Fin (n + 1) → ℤ) i) = m i then tri s u (Fin.cons x y) else 0) = _
  have t : tri s u (Fin.cons x y) = .ofReal (rho (s 0) (x - u 0 0)) * tri (Fin.tail s) (tail u x) y := by
    rw [tri, Fin.prod_univ_succ, e]; rfl
  by_cases a : c 0 x = m 0
  · by_cases b : ∀ i, Fin.tail c i (y i) = Fin.tail m i
    · rw [if_pos a, if_pos b, if_pos (Fin.forall_fin_succ.2 ⟨a, b⟩), t]
    · rw [if_neg b, mul_zero, if_neg fun z => b (Fin.forall_fin_succ.1 z).2]
  · rw [if_neg a, zero_mul, if_neg fun z => a (z 0)]
theorem mass_bounds (c : Fin n → ℤ → κ) (s) {u} (h : Causal u) (m) (lo hi : Fin n → ℝ≥0∞)
    (b : ∀ i v, lo i ≤ one (c i) (s i) v (m i) ∧ one (c i) (s i) v (m i) ≤ hi i) :
    ∏ i, lo i ≤ mass c s u m ∧ mass c s u m ≤ ∏ i, hi i := by
  induction n with
  | zero => simp [mass_zero]
  | succ n ih =>
    have t x := ih (Fin.tail c) (Fin.tail s) (h.tail x) (Fin.tail m) (Fin.tail lo) (Fin.tail hi) fun i => b i.succ
    rw [mass_succ c s h, Fin.prod_univ_succ, Fin.prod_univ_succ]
    exact ⟨(mul_le_mul_left (b 0 _).1 _).trans (ENNReal.tsum_mul_right.ge.trans (ENNReal.tsum_le_tsum fun x => mul_le_mul_right (t x).1 _)),
      (ENNReal.tsum_le_tsum fun x => mul_le_mul_right (t x).2 _).trans (ENNReal.tsum_mul_right.le.trans (mul_le_mul_left (b 0 _).2 _))⟩
theorem cauchy {β : Type} (a b : β → ℝ≥0∞) : (∑' x, a x * b x) ^ 2 ≤ (∑' x, a x) * ∑' x, a x * b x ^ 2 := by
  have h := holder a (fun x => a x * b x ^ 2) (θ := 1 / 2) (by norm_num) (by norm_num)
  have sq (z : ℝ≥0∞) : (z ^ 2) ^ (1 / 2 : ℝ) = z := by rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
  rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num] at h
  simp only [← ENNReal.mul_rpow_of_nonneg _ _ (show (0 : ℝ) ≤ 1 / 2 by norm_num)] at h
  rw [tsum_congr fun x => show (a x * (a x * b x ^ 2)) ^ (1 / 2 : ℝ) = a x * b x by rw [← sq (a x * b x)]; congr 1; ring] at h
  refine (pow_le_pow_left' h 2).trans_eq ?_
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
theorem mass_sq [Fintype κ] (c : Fin n → ℤ → κ) (s) {u} (h : Causal u) (sq : Fin n → ℝ≥0∞)
    (b : ∀ i v, ∑ a, one (c i) (s i) v a ^ 2 ≤ sq i) : ∑ m, mass c s u m ^ 2 ≤ ∏ i, sq i := by
  induction n with
  | zero => simp [mass_zero]
  | succ n ih =>
    have t x := ih (Fin.tail c) (Fin.tail s) (h.tail x) (Fin.tail sq) fun i => b i.succ
    rw [← (Fin.consEquiv fun _ => κ).sum_comp, Fintype.sum_prod_type, Fin.prod_univ_succ]
    refine le_trans (sum_le_sum fun a _ => ?_) ((sum_mul ..).ge.trans (mul_le_mul_left (b 0 (u 0 0)) _))
    simp only [mass_succ c s h, Fin.consEquiv_apply, Fin.cons_zero, Fin.tail_cons]
    refine (sum_le_sum fun m _ => cauchy _ _).trans ?_
    rw [← mul_sum, ← Summable.tsum_finsetSum fun _ _ => ENNReal.summable, pow_two (one ..), mul_assoc]
    refine mul_le_mul_right (le_trans (ENNReal.tsum_le_tsum fun x => ?_) ENNReal.tsum_mul_right.le) _
    rw [← mul_sum]; exact mul_le_mul_right (t x) _

/-- Each positive definite matrix gives triangular weights. The width at i is at least the least spread of the matrix on the
vectors that vanish after i. -/
theorem shape {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) (u₀ : Fin n → ℝ) : ∃ s u, Causal u ∧
    (∀ i (a : ℝ), 0 ≤ a → (∀ r : Fin n → ℝ, (∀ j, i < j → r j = 0) → a ^ 2 * (r ⬝ᵥ r) ≤ r ⬝ᵥ S *ᵥ r) → a ≤ s i) ∧
    ∀ y : Fin n → ℤ, .ofReal (exp (-(((fun i => (y i : ℝ)) - u₀) ⬝ᵥ S⁻¹ *ᵥ ((fun i => (y i : ℝ)) - u₀)) / 2)) = tri s u y := by
  set R := LDL.lowerInv hS
  have low i j (h : i < j) : R i j = 0 := LDL.isLowerTriangular_lowerInv hS h
  have dg : diagonal (LDL.diagEntries hS) = R * S * Rᵀ := by
    have := LDL.diag_eq_lowerInv_conj hS
    rw [conjTranspose_eq_transpose_of_trivial] at this
    rw [← this, LDL.diag]
  set d := LDL.diagEntries hS
  have ne i : R i i ≠ 0 := by
    have := (isUnit_det_of_invertible R).ne_zero
    rw [det_of_isLowerTriangular R fun i j h => low i j h] at this
    exact prod_ne_zero_iff.1 this i (mem_univ i)
  have hd i : d i = R i ⬝ᵥ S *ᵥ R i := by
    have := congrFun (congrFun dg i) i
    rw [diagonal_apply_eq] at this
    rw [this, Matrix.mul_assoc]; rfl
  have d0 i : 0 < d i := hd i ▸ hS.dotProduct_mulVec_pos (x := R i) fun e => ne i (congrFun e i)
  have inv : S⁻¹ = Rᵀ * diagonal (fun i => (d i)⁻¹) * R := by
    refine inv_eq_right_inv ?_
    rw [← Matrix.mul_assoc, mul_eq_one_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← dg, diagonal_mul_diagonal]
    simp [(d0 _).ne']
  refine ⟨fun i => √(d i) / |R i i|, fun i y => u₀ i - (∑ j with j < i, R i j * (y j - u₀ j)) / R i i, fun i y y' e => ?_,
    fun i a ha h => ?_, fun y => ?_⟩
  · simp only; rw [sum_congr rfl fun j hj => by rw [e j (mem_filter.1 hj).2]]
  · rw [le_div_iff₀ (abs_pos.2 (ne i))]
    refine le_sqrt_of_sq_le ?_
    rw [mul_pow, sq_abs, hd]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg a)) (h (R i) (low i))
    rw [sq]; exact single_le_sum (f := fun j => R i j * R i j) (fun j _ => mul_self_nonneg _) (mem_univ i)
  · set x : Fin n → ℝ := (fun i => (y i : ℝ)) - u₀
    have q : x ⬝ᵥ S⁻¹ *ᵥ x = ∑ i, (R *ᵥ x) i ^ 2 / d i := by
      rw [inv, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
      exact sum_congr rfl fun i _ => by rw [mulVec_diagonal]; ring
    have row i : (R *ᵥ x) i = R i i * x i + ∑ j with j < i, R i j * x j := by
      rw [mulVec, dotProduct, ← add_sum_erase _ _ (mem_univ i)]
      congr 1
      refine (sum_subset (fun j hj => by simpa using (mem_filter.1 hj).2.ne) fun j a b => ?_).symm
      rw [low i j (lt_of_le_of_ne (by simpa using b) (mem_erase.1 a).1.symm), zero_mul]
    rw [tri, ← ENNReal.ofReal_prod_of_nonneg fun i _ => (rho_pos _ _).le, q]
    simp only [rho]
    rw [← exp_sum, ← sum_neg_distrib, sum_div]
    congr 2
    refine sum_congr rfl fun i _ => ?_
    have := d0 i; have := ne i
    rw [row, div_pow, sq_sqrt (d0 i).le, sq_abs]
    simp only [x, Pi.sub_apply]
    field_simp
    ring
end PackedResponses.Proof
