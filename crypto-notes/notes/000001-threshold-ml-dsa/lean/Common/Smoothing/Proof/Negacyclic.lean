import Common.Tools.RingSlots
/-! # Negacyclic matrices

The product in `K[X]/(Xⁿ + 1)` as a matrix, and the bound on the number of slots at which a short element can vanish. -/
open Matrix Finset Polynomial

namespace Common.Smoothing

/-- The inequality of means on the eigenvalues of `Mᵀ M`: `(det M)² ≤ (‖M‖_F²/n)^n`. -/
theorem det_sq_le_frobenius {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    (M : Matrix n n ℝ) :
    M.det ^ 2 ≤ ((∑ i, ∑ j, M i j ^ 2) / Fintype.card n) ^ Fintype.card n := by
  have hP := Matrix.posSemidef_conjTranspose_mul_self M
  have hdet : M.det ^ 2 = ∏ i, hP.1.eigenvalues i := by
    have h := hP.1.det_eq_prod_eigenvalues
    simp only [RCLike.ofReal_real_eq_id, id] at h
    rw [← h, det_mul, det_conjTranspose, star_trivial, sq]
  have htr : ∑ i, ∑ j, M i j ^ 2 = ∑ i, hP.1.eigenvalues i := by
    have h := hP.1.trace_eq_sum_eigenvalues
    simp only [RCLike.ofReal_real_eq_id, id] at h
    rw [← h, Finset.sum_comm]
    simp [Matrix.trace, Matrix.mul_apply, sq]
  have hn : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
  have hev := hP.eigenvalues_nonneg
  have h := Real.geom_mean_le_arith_mean_weighted Finset.univ (fun _ => (1 : ℝ) / Fintype.card n)
    (fun i => hP.1.eigenvalues i) (fun _ _ => by positivity) (by simp)
    (fun i _ => hev i)
  rw [hdet, htr]
  have h1 : (∏ i, hP.1.eigenvalues i ^ ((1 : ℝ) / Fintype.card n)) ^ Fintype.card n
      = ∏ i, hP.1.eigenvalues i := by
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (hev i)]
    rw [one_div_mul_cancel hn.ne', Real.rpow_one]
  rw [← h1]
  apply pow_le_pow_left₀ (Finset.prod_nonneg fun i _ => Real.rpow_nonneg (hev i) _)
  refine h.trans (le_of_eq ?_)
  rw [← Finset.mul_sum]; ring

/-- `p^(n - rank (M mod p)) ≤ |det M|` if `det M ≠ 0`. -/
theorem pow_corank_le_det {n : Type*} [Fintype n] [DecidableEq n] (p : ℕ) [Fact p.Prime]
    (M : Matrix n n ℤ) (hM : M.det ≠ 0) :
    p ^ (Fintype.card n - (M.map (Int.castRingHom (ZMod p))).rank) ≤ M.det.natAbs := by
  classical
  set Mp := M.map (Int.castRingHom (ZMod p)) with hMp
  set V := LinearMap.range Mp.mulVecLin with hV
  set N := LinearMap.range M.mulVecLin with hN
  have hinj : Function.Injective M.mulVecLin := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    by_contra hne
    exact hM (Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hne, hv⟩)
  have hcard : M.det.natAbs = Nat.card ((n → ℤ) ⧸ N) := by
    rw [← Submodule.natAbs_det_equiv N (LinearEquiv.ofInjective M.mulVecLin hinj)]
    congr 1
    rw [← LinearMap.det_toLin' M]
    congr 1
  let red : (n → ℤ) →+ (n → ZMod p) :=
    { toFun := fun v i => (v i : ZMod p)
      map_zero' := by ext; simp
      map_add' := by intro a b; ext; simp }
  let φ : (n → ℤ) →+ ((n → ZMod p) ⧸ V) := V.mkQ.toAddMonoidHom.comp red
  have hsurj : Function.Surjective φ := by
    intro y
    obtain ⟨x, rfl⟩ := V.mkQ_surjective y
    refine ⟨fun i => ((x i).val : ℤ), ?_⟩
    simp only [φ, red, AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, AddMonoidHom.coe_mk,
      ZeroHom.coe_mk]
    congr 1
    ext i; simp
  have hle : N.toAddSubgroup ≤ φ.ker := by
    rintro _ ⟨v, rfl⟩
    rw [AddMonoidHom.mem_ker]
    simp only [φ, AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero]
    refine ⟨red v, ?_⟩
    ext i
    simp [red, hMp, Matrix.mulVec, dotProduct]
  have hdvd := AddSubgroup.index_dvd_of_le hle
  have hker : φ.ker.index = p ^ (Fintype.card n - Mp.rank) := by
    rw [AddSubgroup.index_ker, AddMonoidHom.range_eq_top.mpr hsurj, AddSubgroup.card_top,
      Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod]
    congr 1
    have := Submodule.finrank_quotient_add_finrank V
    rw [Module.finrank_fintype_fun_eq_card] at this
    have h2 : Mp.rank = Module.finrank (ZMod p) V := rfl
    omega
  have hidx : N.toAddSubgroup.index = M.det.natAbs := by
    rw [hcard]; rfl
  rw [hker, hidx] at hdvd
  exact Nat.le_of_dvd (Int.natAbs_pos.mpr hM) hdvd

section Ring
set_option linter.unusedSectionVars false
variable {n : ℕ} [NeZero n] {K : Type*} [CommRing K]

/-- The negacyclic matrix of `D`: column `j` holds the coefficients of `X^j D`. -/
def nega (D : Fin n → K) : Matrix (Fin n) (Fin n) K :=
  fun i j => if j ≤ i then D (i - j) else -D (i - j)

/-- The product of two coefficient vectors in `K[X]/(Xⁿ + 1)`. -/
def rmul (a b : Fin n → K) : Fin n → K := nega a *ᵥ b

/-- The polynomial with the given coefficients. -/
noncomputable def toPoly (a : Fin n → K) : K[X] := ∑ i : Fin n, C (a i) * X ^ (i : ℕ)

omit [NeZero n] in
theorem coeff_toPoly (a : Fin n → K) (i : Fin n) : (toPoly a).coeff i = a i := by
  simp [toPoly, Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow, Fin.val_inj]

theorem rmul_eval (x : K) (hx : x ^ n = -1) (a b : Fin n → K) :
    ∑ i, rmul a b i * x ^ (i : ℕ) = (∑ i, a i * x ^ (i : ℕ)) * ∑ j, b j * x ^ (j : ℕ) := by
  simp only [rmul, Matrix.mulVec, dotProduct, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm (s := univ) (t := univ) (f := fun i j => a i * x ^ (i : ℕ) * (b j * x ^ (j : ℕ)))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Equiv.sum_comp (Equiv.addRight j)]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Equiv.coe_addRight, nega, add_sub_cancel_right]
  have hk := k.2
  have hj := j.2
  have hv := Fin.val_add_eq_ite k j
  by_cases h : n ≤ (k : ℕ) + j
  · rw [if_pos h] at hv
    have hlt : ¬ j ≤ k + j := by rw [Fin.le_def, hv]; omega
    have hp : x ^ (k : ℕ) * x ^ (j : ℕ) = -x ^ ((k + j : Fin n) : ℕ) := by
      rw [← pow_add, hv, show (k : ℕ) + j = ((k : ℕ) + j - n) + n by omega, pow_add, hx]
      simp
    rw [if_neg hlt]
    linear_combination (-(a k * b j)) * hp
  · rw [if_neg h] at hv
    have hle : j ≤ k + j := by rw [Fin.le_def, hv]; omega
    rw [if_pos hle, hv, pow_add]
    ring

theorem nega_map {L : Type*} [CommRing L] (f : K →+* L) (D : Fin n → K) :
    (nega D).map f = nega (fun i => f (D i)) := by
  ext i j
  simp only [nega, Matrix.map_apply]
  split_ifs <;> simp

theorem rmul_map {L : Type*} [CommRing L] (f : K →+* L) (a b : Fin n → K) (i : Fin n) :
    f (rmul a b i) = rmul (fun i => f (a i)) (fun i => f (b i)) i := by
  simp only [rmul, ← nega_map, Matrix.mulVec, dotProduct, map_sum, map_mul, Matrix.map_apply]

/-- `rmul` is the product of polynomials modulo `Xⁿ + 1`. -/
theorem toPoly_rmul [Nontrivial K] (a b : Fin n → K) :
    toPoly (rmul a b) = (toPoly a * toPoly b) %ₘ (X ^ n + 1) := by
  have hm : (X ^ n + 1 : K[X]).Monic := by
    simpa using Polynomial.monic_X_pow_add_C (1 : K) (NeZero.ne n)
  have hd : (X ^ n + 1 : K[X]).degree = n := by
    simpa using Polynomial.degree_X_pow_add_C (Nat.pos_of_ne_zero (NeZero.ne n)) (1 : K)
  have hx : AdjoinRoot.root (X ^ n + 1 : K[X]) ^ n = -1 := by
    have := AdjoinRoot.eval₂_root (X ^ n + 1 : K[X])
    simp only [eval₂_add, eval₂_X_pow, eval₂_one] at this
    linear_combination this
  have hmk : ∀ c : Fin n → K, AdjoinRoot.mk (X ^ n + 1 : K[X]) (toPoly c) =
      ∑ i, AdjoinRoot.of (X ^ n + 1 : K[X]) (c i) * AdjoinRoot.root (X ^ n + 1 : K[X]) ^ (i : ℕ) := by
    intro c
    simp [toPoly, map_sum]
  have hdvd : (X ^ n + 1 : K[X]) ∣ toPoly a * toPoly b - toPoly (rmul a b) := by
    rw [← AdjoinRoot.mk_eq_mk, map_mul, hmk, hmk, hmk, ← rmul_eval _ hx]
    simp only [rmul_map]
  rw [Polynomial.modByMonic_eq_of_dvd_sub hm hdvd, (Polynomial.modByMonic_eq_self_iff hm).2]
  rw [hd]
  exact Polynomial.degree_sum_fin_lt _

theorem rmul_comm [Nontrivial K] (a b : Fin n → K) : rmul a b = rmul b a := by
  ext i
  rw [← coeff_toPoly (rmul a b), ← coeff_toPoly (rmul b a), toPoly_rmul, toPoly_rmul, mul_comm]

theorem rmul_add_left (a a' b : Fin n → K) : rmul (a + a') b = rmul a b + rmul a' b := by
  have : nega (a + a') = nega a + nega a' := by
    ext i j
    simp only [nega, Matrix.add_apply, Pi.add_apply]
    split_ifs <;> ring
  simp [rmul, this, Matrix.add_mulVec]

theorem rmul_zero_left (b : Fin n → K) : rmul 0 b = 0 := by
  have : nega (0 : Fin n → K) = 0 := by
    ext i j
    simp [nega]
  simp [rmul, this]

theorem rmul_sub_right (a b b' : Fin n → K) : rmul a (b - b') = rmul a b - rmul a b' := by
  simp [rmul, Matrix.mulVec_sub]

theorem frobenius_nega (D : Fin n → K) : ∑ i, ∑ j, nega D i j ^ 2 = n * ∑ k, D k ^ 2 := by
  have : ∀ i : Fin n, ∑ j, nega D i j ^ 2 = ∑ k, D k ^ 2 := by
    intro i
    rw [← Equiv.sum_comp (Equiv.subLeft i) (fun k => D k ^ 2)]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [nega, Equiv.subLeft_apply]
    split_ifs <;> ring
  simp [this]

/-- The algebraic norm of `D` is at most `‖D‖₂ⁿ`. -/
theorem det_nega_sq_le (D : Fin n → ℤ) : (nega D).det ^ 2 ≤ (∑ k, D k ^ 2) ^ n := by
  have h := det_sq_le_frobenius ((nega D).map (Int.castRingHom ℝ))
  rw [nega_map, frobenius_nega, ← nega_map, Fintype.card_fin] at h
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  rw [mul_div_cancel_left₀ _ hn] at h
  have h2 : ((nega D).map (Int.castRingHom ℝ)).det = ((nega D).det : ℝ) :=
    ((Int.castRingHom ℝ).map_det (nega D)).symm
  rw [h2] at h
  simp only [eq_intCast] at h
  exact_mod_cast h

end Ring

/-- `X^256 + 1` is irreducible over `ℚ`, so a nonzero element has a nonzero norm. -/
theorem det_nega_ne_zero (D : Fin 256 → ℤ) (hD : D ≠ 0) : (nega D).det ≠ 0 := by
  intro h0
  obtain ⟨v, hv, hmul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
  have hζ := Complex.isPrimitiveRoot_exp 512 (by norm_num)
  set ζ := Complex.exp (2 * Real.pi * Complex.I / (512 : ℕ))
  have hx : ζ ^ 256 = -1 :=
    (hζ.pow (by norm_num) (show 512 = 256 * 2 by norm_num)).eq_neg_one_of_two_right
  have hdeg : (minpoly ℚ ζ).natDegree = 256 := by
    rw [← Polynomial.cyclotomic_eq_minpoly_rat hζ (by norm_num), Polynomial.natDegree_cyclotomic,
      show 512 = 2 ^ 9 by norm_num, Nat.totient_prime_pow Nat.prime_two (by norm_num)]
    norm_num
  have hli : LinearIndependent ℚ fun i : Fin 256 => ζ ^ (i : ℕ) := by
    have := linearIndependent_pow (K := ℚ) ζ
    rw [hdeg] at this
    exact this
  have hz : ∀ c : Fin 256 → ℤ, ∑ i, (c i : ℂ) * ζ ^ (i : ℕ) = 0 → c = 0 := by
    intro c hc
    have := Fintype.linearIndependent_iff.mp hli (fun i => (c i : ℚ)) (by
      simp only [Rat.smul_def, Rat.cast_intCast]; exact hc)
    ext i
    exact_mod_cast this i
  have he := rmul_eval ζ hx (fun i => (D i : ℂ)) (fun i => (v i : ℂ))
  have hzero : ∀ i, rmul (fun i => (D i : ℂ)) (fun i => (v i : ℂ)) i = 0 := by
    intro i
    have := rmul_map (Int.castRingHom ℂ) D v i
    simp only [eq_intCast] at this
    rw [← this, rmul, hmul]
    simp
  simp only [hzero, zero_mul, Finset.sum_const_zero] at he
  rcases mul_eq_zero.mp he.symm with h | h
  · exact hD (hz D h)
  · exact hv (hz v h)

/-- An element of `R_q`, by its coefficients. -/
abbrev Rq := Fin 256 → Fq

/-- The public matrix, with entries in `Rq`. It is `Common.Mat`. -/
abbrev Mat := Fin 6 → Fin 5 → Rq

/-- A nonzero `D` with `‖D‖² ≤ s` and `s^256 < q^(2(j + 1))` has corank at most `j` modulo `q`. -/
theorem rank_nega_ge (D : Fin 256 → ℤ) (hD : D ≠ 0) (s j : ℕ) (hs : ∑ k, D k ^ 2 ≤ s)
    (hj : s ^ 256 < q ^ (2 * (j + 1))) :
    256 - j ≤ (nega (fun i => (D i : Fq))).rank := by
  have h1 := pow_corank_le_det q (nega D) (det_nega_ne_zero D hD)
  rw [nega_map, Fintype.card_fin] at h1
  simp only [eq_intCast] at h1
  have h2 := det_nega_sq_le D
  have h3 : (nega D).det ^ 2 ≤ (s : ℤ) ^ 256 :=
    h2.trans (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => sq_nonneg _) hs _)
  have h4 : (nega D).det.natAbs ^ 2 ≤ s ^ 256 := by
    have : (((nega D).det.natAbs ^ 2 : ℕ) : ℤ) ≤ ((s ^ 256 : ℕ) : ℤ) := by
      push_cast; rw [sq_abs]; exact h3
    exact_mod_cast this
  by_contra hlt
  have h5 : q ^ (j + 1) ≤ (nega D).det.natAbs :=
    (Nat.pow_le_pow_right (by norm_num [q]) (by omega)).trans h1
  have h6 : q ^ (2 * (j + 1)) ≤ s ^ 256 := by
    rw [mul_comm, pow_mul]
    exact (Nat.pow_le_pow_left h5 2).trans h4
  omega

/-- The number of slots at which `D` vanishes is at most the corank of its matrix. -/
theorem slots_add_rank_le {F : Type*} [Field F] {n j : ℕ} [NeZero n] (hjn : j ≤ n)
    (D : Fin n → F) (ψ : Fin j → F) (hψ : Function.Injective ψ) (hroot : ∀ i, ψ i ^ n = -1)
    (hD : ∀ i, ∑ k, D k * ψ i ^ (k : ℕ) = 0) : j + (nega D).rank ≤ n := by
  classical
  let W : Matrix (Fin j) (Fin n) F := fun i k => ψ i ^ (k : ℕ)
  have hW : W * nega D = 0 := by
    ext i k
    have := rmul_eval (ψ i) (hroot i) D (Pi.single k 1)
    rw [hD i, zero_mul] at this
    simp only [rmul, Matrix.mulVec_single_one, Matrix.col_apply] at this
    rw [Matrix.mul_apply, Matrix.zero_apply, ← this]
    exact Finset.sum_congr rfl fun l _ => mul_comm (ψ i ^ (l : ℕ)) _
  have hli : LinearIndependent F W.row := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have := Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero (v := c) hψ fun i => by
      have := congrFun hc (Fin.castLE hjn i)
      simpa [W, Matrix.row, Finset.sum_apply] using this
    exact fun i => congrFun this i
  have := Matrix.rank_add_rank_le_card_of_mul_eq_zero hW
  rwa [hli.rank_matrix, Fintype.card_fin, Fintype.card_fin] at this

end Common.Smoothing
