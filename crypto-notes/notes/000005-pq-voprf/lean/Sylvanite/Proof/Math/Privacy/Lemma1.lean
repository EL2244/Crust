import Sylvanite.Proof.Math.Privacy.Poisson

/-! # Smoothing lemma: Gaussian sums over shifted integer lattices -/

namespace Sylvanite.Privacy

open scoped ENNReal BigOperators
open Real Matrix

/-- The Schur complement of the top-left entry. -/
noncomputable def schur {n : ℕ} (Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => Q i.succ j.succ - Q i.succ 0 / Q 0 0 * Q 0 j.succ

theorem det_schur {n : ℕ} (Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (h : Q 0 0 ≠ 0) :
    Q.det = Q 0 0 * (schur Q).det := by
  let c : Fin (n + 1) → ℝ := Fin.cons 0 fun i => Q i.succ 0 / Q 0 0
  let B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := Matrix.of fun i j => Q i j - c i * Q 0 j
  have hB : Q.det = B.det := by
    refine det_eq_of_forall_row_eq_smul_add_const c 0 rfl fun i j => ?_
    simp [B, c]
  rw [hB, det_succ_column_zero, Fin.sum_univ_succ, Finset.sum_eq_zero]
  · simp only [B, c, of_apply, Fin.cons_zero, Fin.val_zero, pow_zero, one_mul, zero_mul, sub_zero,
      add_zero, Fin.succAbove_zero]
    rfl
  · intro i _
    simp [B, c, h]

theorem quad_schur {n : ℕ} (Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (hs : Q.IsSymm)
    (h : Q 0 0 ≠ 0) (x : Fin (n + 1) → ℝ) :
    x ⬝ᵥ Q *ᵥ x = Q 0 0 * (x 0 + (∑ j : Fin n, Q 0 j.succ * x j.succ) / Q 0 0) ^ 2 +
      (fun i => x (Fin.succ i)) ⬝ᵥ schur Q *ᵥ fun i => x (Fin.succ i) := by
  have h1 : ∀ i : Fin n, Q i.succ 0 = Q 0 i.succ := fun i => hs.apply _ _
  have h2 : ∑ i : Fin n, x i.succ * ∑ j : Fin n,
      (Q i.succ j.succ - Q 0 i.succ / Q 0 0 * Q 0 j.succ) * x j.succ =
      ∑ i : Fin n, x i.succ * ∑ j : Fin n, Q i.succ j.succ * x j.succ -
        (∑ j : Fin n, Q 0 j.succ * x j.succ) ^ 2 / Q 0 0 := by
    rw [sq, mul_div_right_comm, Finset.sum_div, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
    ring
  have h3 : ∑ i : Fin n, x i.succ * (Q 0 i.succ * x 0 + ∑ j : Fin n, Q i.succ j.succ * x j.succ) =
      x 0 * (∑ j : Fin n, Q 0 j.succ * x j.succ) +
        ∑ i : Fin n, x i.succ * ∑ j : Fin n, Q i.succ j.succ * x j.succ := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp only [dotProduct, mulVec, Fin.sum_univ_succ, schur, of_apply, h1, h2, h3]
  field_simp
  ring

theorem lemma1_fin {η : ℝ} (hη : 0 < η) (hε : eps1 η ≤ 1) (n : ℕ) :
    ∀ (Q : Matrix (Fin n) (Fin n) ℝ), Q.IsSymm → (∀ x, x ≠ 0 → 0 < x ⬝ᵥ Q *ᵥ x) →
      (∀ x, x ⬝ᵥ Q *ᵥ x ≤ (x ⬝ᵥ x) / η ^ 2) → 0 < Q.det ∧ ∀ c : Fin n → ℝ,
      ENNReal.ofReal ((1 - eps1 η) ^ n / √Q.det) ≤
        ∑' a : Fin n → ℤ, rho (((fun i => (a i : ℝ)) - c) ⬝ᵥ Q *ᵥ ((fun i => (a i : ℝ)) - c)) ∧
      ∑' a : Fin n → ℤ, rho (((fun i => (a i : ℝ)) - c) ⬝ᵥ Q *ᵥ ((fun i => (a i : ℝ)) - c)) ≤
        ENNReal.ofReal ((1 + eps1 η) ^ n / √Q.det) := by
  induction n with
  | zero => intro Q _ _ _; simp
  | succ n ih =>
    intro Q hs hp hl
    have e0 : (Pi.single 0 1 : Fin (n + 1) → ℝ) ⬝ᵥ Q *ᵥ Pi.single 0 1 = Q 0 0 := by simp
    have hq : 0 < Q 0 0 := e0 ▸ hp _ (by simp)
    have hq' : Q 0 0 ≤ 1 / η ^ 2 := by simpa [e0] using hl (Pi.single 0 1)
    have hsS : (schur Q).IsSymm := by
      ext i j
      simp only [schur, transpose_apply, of_apply, hs.apply i.succ j.succ, hs.apply 0 i.succ,
        hs.apply 0 j.succ]
      ring
    have hpS : ∀ x, x ≠ 0 → 0 < x ⬝ᵥ schur Q *ᵥ x := by
      intro x hx
      have := hp (Fin.cons (-((∑ j : Fin n, Q 0 j.succ * x j) / Q 0 0)) x) (by
        intro h; apply hx; funext i; simpa using congrFun h i.succ)
      rw [quad_schur Q hs hq.ne'] at this
      simpa using this
    have hlS : ∀ x, x ⬝ᵥ schur Q *ᵥ x ≤ (x ⬝ᵥ x) / η ^ 2 := by
      intro x
      have := hl (Fin.cons 0 x)
      rw [quad_schur Q hs hq.ne'] at this
      simp only [Fin.cons_zero, Fin.cons_succ, dotProduct, Fin.sum_univ_succ, mul_zero,
        zero_add] at this ⊢
      nlinarith [mul_nonneg hq.le (sq_nonneg ((∑ j : Fin n, Q 0 j.succ * x j) / Q 0 0))]
    obtain ⟨hd, H⟩ := ih (schur Q) hsS hpS hlS
    rw [det_schur Q hq.ne']
    refine ⟨mul_pos hq hd, fun c => ?_⟩
    set s : ℝ := 1 / √(Q 0 0) with hsdef
    have hsq : 0 < √(Q 0 0) := sqrt_pos.2 hq
    have hs2 : s ^ 2 = 1 / Q 0 0 := by rw [hsdef, div_pow, sq_sqrt hq.le, one_pow]
    have hηs : η ≤ s := by
      refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
      rw [hs2, le_div_iff₀ hq]
      rw [le_div_iff₀ (by positivity)] at hq'
      linarith
    let c' : Fin n → ℝ := fun i => c i.succ
    let f : (Fin n → ℤ) → ℝ≥0∞ := fun a =>
      rho (((fun i => (a i : ℝ)) - c') ⬝ᵥ schur Q *ᵥ ((fun i => (a i : ℝ)) - c'))
    let z : (Fin n → ℤ) → ℝ := fun a =>
      c 0 - (∑ j : Fin n, Q 0 j.succ * (a j - c j.succ)) / Q 0 0
    have key : ∑' a : Fin (n + 1) → ℤ,
        rho (((fun i => (a i : ℝ)) - c) ⬝ᵥ Q *ᵥ ((fun i => (a i : ℝ)) - c)) =
        ∑' a : Fin n → ℤ, (∑' m : ℤ, rho ((m - z a) ^ 2 / s ^ 2)) * f a := by
      rw [← (Fin.consEquiv fun _ => ℤ).tsum_eq, ENNReal.tsum_prod', ENNReal.tsum_comm]
      refine tsum_congr fun a => ?_
      rw [← ENNReal.tsum_mul_right]
      refine tsum_congr fun m => ?_
      rw [quad_schur Q hs hq.ne', rho_add]
      congr 2
      simp only [Fin.consEquiv_apply, Pi.sub_apply, Fin.cons_zero, Fin.cons_succ, hs2, z]
      field_simp
      ring
    have hε0 := eps1_nonneg η
    rw [key, sqrt_mul hq.le]
    constructor
    · calc _ = ENNReal.ofReal (s * (1 - eps1 η)) *
            ENNReal.ofReal ((1 - eps1 η) ^ n / √(schur Q).det) := by
            rw [← ENNReal.ofReal_mul (mul_nonneg (by positivity) (by linarith)), hsdef]
            congr 1; field_simp; ring
        _ ≤ ENNReal.ofReal (s * (1 - eps1 η)) * ∑' a, f a := by gcongr; exact (H c').1
        _ ≤ _ := by
            rw [← ENNReal.tsum_mul_left]
            exact ENNReal.tsum_le_tsum fun a => by gcongr; exact (tsum_rho_one_dim hη hηs _).1
    · calc _ ≤ ∑' a, ENNReal.ofReal (s * (1 + eps1 η)) * f a :=
            ENNReal.tsum_le_tsum fun a => by gcongr; exact (tsum_rho_one_dim hη hηs _).2
        _ ≤ ENNReal.ofReal (s * (1 + eps1 η)) *
            ENNReal.ofReal ((1 + eps1 η) ^ n / √(schur Q).det) := by
            rw [ENNReal.tsum_mul_left]; gcongr; exact (H c').2
        _ = _ := by
            rw [← ENNReal.ofReal_mul (by positivity), hsdef]
            congr 1; field_simp; ring

variable {D K : Type*} [Fintype D] [DecidableEq D] [Fintype K]

/-- **Smoothing lemma.** If Q is positive definite with largest eigenvalue at most 1/η², the Gaussian
sum over ℤ^D about any centre c is det(Q)^(-1/2) up to a factor (1 ± eps1 η)^D. -/
theorem lemma1 {η : ℝ} (hη : 0 < η) (hε : eps1 η ≤ 1) (Q : Matrix D D ℝ) (hQ : Q.PosDef)
    (hle : ∀ x, x ⬝ᵥ Q *ᵥ x ≤ (x ⬝ᵥ x) / η ^ 2) (c : D → ℝ) :
    ENNReal.ofReal ((1 - eps1 η) ^ Fintype.card D / √Q.det) ≤
        ∑' a : D → ℤ, rho (((fun i => (a i : ℝ)) - c) ⬝ᵥ Q *ᵥ ((fun i => (a i : ℝ)) - c)) ∧
      ∑' a : D → ℤ, rho (((fun i => (a i : ℝ)) - c) ⬝ᵥ Q *ᵥ ((fun i => (a i : ℝ)) - c)) ≤
        ENNReal.ofReal ((1 + eps1 η) ^ Fintype.card D / √Q.det) := by
  let e := (Fintype.equivFin D).symm
  have hq : ∀ x : Fin (Fintype.card D) → ℝ,
      x ⬝ᵥ Q.submatrix e e *ᵥ x = (x ∘ e.symm) ⬝ᵥ Q *ᵥ (x ∘ e.symm) := by
    intro x
    rw [submatrix_mulVec_equiv, ← comp_equiv_symm_dotProduct]
  have hn : ∀ x : Fin (Fintype.card D) → ℝ, (x ∘ e.symm) ⬝ᵥ (x ∘ e.symm) = x ⬝ᵥ x :=
    fun x => comp_equiv_dotProduct_comp_equiv x x e.symm
  have hsym : Q.IsSymm := by simpa [IsSymm, IsHermitian] using hQ.isHermitian
  obtain ⟨-, H⟩ := lemma1_fin hη hε _ (Q.submatrix e e) (hsym.submatrix e)
    (fun x hx => by
      rw [hq]
      exact hQ.dotProduct_mulVec_pos (x := x ∘ e.symm) fun h => hx <|
        funext fun i => by simpa using congrFun h (e i))
    (fun x => by rw [hq, ← hn]; exact hle _)
  have H := H (c ∘ e)
  rw [det_submatrix_equiv_self] at H
  have : ∑' a : D → ℤ, rho (((fun i => (a i : ℝ)) - c) ⬝ᵥ Q *ᵥ ((fun i => (a i : ℝ)) - c)) =
      ∑' a : Fin (Fintype.card D) → ℤ, rho (((fun i => (a i : ℝ)) - c ∘ e) ⬝ᵥ
        Q.submatrix e e *ᵥ ((fun i => (a i : ℝ)) - c ∘ e)) := by
    rw [← (Equiv.arrowCongr e (Equiv.refl ℤ)).tsum_eq]
    refine tsum_congr fun a => ?_
    rw [hq]
    congr 2
    · funext i; simp
    · congr 1; funext i; simp
  rwa [this]

omit [DecidableEq D] in
/-- An operator bound on integer vectors extends to real vectors. -/
theorem real_bound_of_int (L : Matrix K D ℝ) {σ2 : ℝ}
    (h : ∀ n : D → ℤ, ∑ k, (L *ᵥ fun i => (n i : ℝ)) k ^ 2 ≤ σ2 * sqNorm n) (x : D → ℝ) :
    ∑ k, (L *ᵥ x) k ^ 2 ≤ σ2 * ∑ i, x i ^ 2 := by
  have hd : DenseRange (fun (r : D → ℚ) i => (r i : ℝ)) :=
    DenseRange.piMap (f := fun _ : D => ((↑) : ℚ → ℝ)) fun _ => Rat.denseRange_cast
  refine hd.induction_on x (isClosed_le ?_ ?_) fun r => ?_
  · simp only [mulVec, dotProduct]; fun_prop
  · fun_prop
  · obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) r
    choose n hn using hb
    have hb0 : ((b : ℤ) : ℝ) ≠ 0 := by exact_mod_cast nonZeroDivisors.coe_ne_zero b
    have hn' : (fun i => (n i : ℝ)) = ((b : ℤ) : ℝ) • fun i => (r i : ℝ) := by
      funext i
      have := congrArg ((↑) : ℚ → ℝ) (hn i)
      simpa using this
    have h1 := h n
    have h2 : sqNorm n = ((b : ℤ) : ℝ) ^ 2 * ∑ i, (r i : ℝ) ^ 2 := by
      rw [sqNorm, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [congrFun hn' i]; simp [mul_pow]
    rw [hn', mulVec_smul, h2] at h1
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum] at h1
    refine le_of_mul_le_mul_left ?_ (sq_pos_of_ne_zero hb0)
    linarith

omit [DecidableEq D] in
/-- The smoothing lemma for the exponent ‖L (n + c) + b‖²: the sum over n does not depend on c, up to
(1 ± eps1 η)^D. -/
theorem lemma1_shift {η : ℝ} (hη : 0 < η) (hε : eps1 η ≤ 1) (L : Matrix K D ℝ)
    (hinj : ∀ x, L *ᵥ x = 0 → x = 0)
    (hle : ∀ n : D → ℤ, ∑ k, (L *ᵥ fun i => (n i : ℝ)) k ^ 2 ≤ sqNorm n / η ^ 2) (b : K → ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ c : D → ℝ,
      ENNReal.ofReal ((1 - eps1 η) ^ Fintype.card D * C) ≤
        ∑' n : D → ℤ, rho (∑ k, ((L *ᵥ ((fun i => (n i : ℝ)) + c)) k + b k) ^ 2) ∧
      ∑' n : D → ℤ, rho (∑ k, ((L *ᵥ ((fun i => (n i : ℝ)) + c)) k + b k) ^ 2) ≤
        ENNReal.ofReal ((1 + eps1 η) ^ Fintype.card D * C) := by
  classical
  have hq : ∀ x y, x ⬝ᵥ (Lᵀ * L) *ᵥ y = (L *ᵥ x) ⬝ᵥ (L *ᵥ y) := by
    intro x y
    rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  have hQ : (Lᵀ * L).PosDef := by
    have := PosDef.conjTranspose_mul_self L (fun x y h => sub_eq_zero.1 (hinj _ (by
      rw [mulVec_sub]; exact sub_eq_zero.2 h)))
    simpa using this
  have hl : ∀ x, x ⬝ᵥ (Lᵀ * L) *ᵥ x ≤ (x ⬝ᵥ x) / η ^ 2 := by
    intro x
    have := real_bound_of_int L (σ2 := 1 / η ^ 2) (fun n => by rw [one_div_mul_eq_div]; exact hle n) x
    rw [one_div_mul_eq_div] at this
    rw [hq]
    simpa only [dotProduct, ← sq] using this
  obtain ⟨v, hv⟩ : ∃ v, (Lᵀ * L) *ᵥ v = Lᵀ *ᵥ b :=
    ⟨(Lᵀ * L)⁻¹ *ᵥ (Lᵀ *ᵥ b), by
      rw [mulVec_mulVec, mul_nonsing_inv _ hQ.det_pos.ne'.isUnit, one_mulVec]⟩
  set r : ℝ := (b - L *ᵥ v) ⬝ᵥ (b - L *ᵥ v)
  have hsq : ∀ x, ∑ k, ((L *ᵥ x) k + b k) ^ 2 = (x + v) ⬝ᵥ (Lᵀ * L) *ᵥ (x + v) + r := by
    intro x
    have h0 : (L *ᵥ (x + v)) ⬝ᵥ (b - L *ᵥ v) = 0 := by
      rw [dotProduct_sub, ← hq, hv, dotProduct_mulVec, vecMul_transpose, sub_self]
    have h1 : ∑ k, ((L *ᵥ x) k + b k) ^ 2 =
        (L *ᵥ (x + v) + (b - L *ᵥ v)) ⬝ᵥ (L *ᵥ (x + v) + (b - L *ᵥ v)) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [mulVec_add, Pi.add_apply, Pi.sub_apply]; ring
    rw [h1, hq, add_dotProduct, dotProduct_add, dotProduct_add, h0, dotProduct_comm (b - L *ᵥ v) (L *ᵥ (x + v)), h0]
    simp [r]
  have hd := sqrt_pos.2 hQ.det_pos
  refine ⟨exp (-π * r) / √(Lᵀ * L).det, by positivity, fun c => ?_⟩
  have H := lemma1 hη hε _ hQ hl (-(c + v))
  simp only [hsq, rho_add, ENNReal.tsum_mul_right, add_assoc]
  simp only [sub_neg_eq_add] at H
  have hε0 := eps1_nonneg η
  have h1 : 0 ≤ 1 - eps1 η := by linarith
  constructor
  · refine le_trans (le_of_eq ?_) (mul_le_mul_left H.1 _)
    rw [rho, ← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
  · refine le_trans (mul_le_mul_left H.2 _) (le_of_eq ?_)
    rw [rho, ← ENNReal.ofReal_mul (by positivity)]; congr 1; ring

/-- The hypotheses of the smoothing lemma hold for η = 2 and Q = I / 4. -/
example : eps1 2 ≤ 1 ∧ ((1 / 4 : ℝ) • (1 : Matrix D D ℝ)).PosDef ∧
    ∀ x : D → ℝ, x ⬝ᵥ ((1 / 4 : ℝ) • (1 : Matrix D D ℝ)) *ᵥ x ≤ (x ⬝ᵥ x) / 2 ^ 2 :=
  ⟨(eps1_le_two_pow two_pos le_rfl (by norm_num)).trans (by norm_num),
    PosDef.one.smul (by norm_num), fun x => by
      rw [smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]; linarith⟩

end Sylvanite.Privacy
