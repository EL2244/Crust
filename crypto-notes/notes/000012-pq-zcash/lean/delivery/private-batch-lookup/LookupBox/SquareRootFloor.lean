import Mathlib
/-! The count of served sets and the square-root floor. -/
open Finset Matrix MvPolynomial
namespace LookupBox.Floor
variable {F : Type*} [Field F] {R N k Q : ℕ}

/-- S is served: for some upload x the reply T(x) D fixes D on S, for all D. -/
def Served (T : Matrix (Fin R) (Fin N) (MvPolynomial (Fin k) F)) (S : Finset (Fin N)) : Prop :=
  ∃ x : Fin k → F, ∀ D D' : Fin N → F, T.map (eval x) *ᵥ D = T.map (eval x) *ᵥ D' → ∀ i ∈ S, D i = D' i

theorem row (A : Matrix (Fin R) (Fin N) F) (i) (h : ∀ D, A *ᵥ D = 0 → D i = 0) : ∃ l : Fin R → F, l ᵥ* A = Pi.single i 1 := by
  have : (LinearMap.proj i : Module.Dual F (Fin N → F)) ∈ LinearMap.range A.mulVecLin.dualMap := by
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
    exact fun D hD => h D hD
  obtain ⟨ψ, hψ⟩ := this
  refine ⟨fun r => ψ (fun j => if r = j then 1 else 0), funext fun j => ?_⟩
  have := congrArg (fun φ => φ (Pi.single j 1)) hψ
  simp only [LinearMap.dualMap_apply, mulVecLin_apply, mulVec_single_one, LinearMap.proj_apply] at this
  rw [LinearMap.pi_apply_eq_sum_univ] at this
  rw [Pi.single_apply, ← show (Pi.single j 1 : Fin N → F) i = if j = i then 1 else 0 by simp [Pi.single_apply, eq_comm], ← this]
  simp [vecMul, dotProduct, mul_comm]

theorem det_rows (L : Matrix (Fin Q) (Fin R) F) (B : Matrix (Fin R) (Fin Q) F) :
    (L * B).det = ∑ J : Fin Q → Fin R, (∏ a, L a (J a)) * (B.submatrix J id).det := by
  rw [← det_transpose, transpose_mul]
  simp only [det_apply', mul_apply, prod_univ_sum, mul_sum, Fintype.piFinset_univ]
  rw [sum_comm]
  refine sum_congr rfl fun J _ => ?_
  rw [← mul_sum, ← det_apply', ← det_transpose, det_apply', mul_sum]
  refine sum_congr rfl fun σ _ => ?_
  simp only [transpose_apply, submatrix_apply, id, prod_mul_distrib]; ring

/-- the use made of Cauchy-Binet: a relation among the Q-minors holds for det (L B) -/
theorem minors {ι : Type*} [Fintype ι] (g : ι → F) (B : ι → Matrix (Fin R) (Fin Q) F)
    (h : ∀ (J : Finset (Fin R)) (hJ : #J = Q), ∑ s, g s * ((B s).submatrix (J.orderEmbOfFin hJ) id).det = 0)
    (L : Matrix (Fin Q) (Fin R) F) : ∑ s, g s * (L * B s).det = 0 := by
  have all (J : Fin Q → Fin R) : ∑ s, g s * ((B s).submatrix J id).det = 0 := by
    by_cases hi : Function.Injective J
    · have hc : #(univ.image J) = Q := by rw [card_image_of_injective _ hi]; simp
      have ex (a) : ∃ b, (univ.image J).orderEmbOfFin hc b = J a := by
        have : J a ∈ Set.range ((univ.image J).orderEmbOfFin hc) := by rw [range_orderEmbOfFin]; simp
        exact this
      choose f hf using ex
      have fi : Function.Injective f := fun a b e => hi (by rw [← hf a, ← hf b, e])
      let σ : Equiv.Perm (Fin Q) := Equiv.ofBijective f (Finite.injective_iff_bijective.1 fi)
      have e (s) : (B s).submatrix J id = ((B s).submatrix ((univ.image J).orderEmbOfFin hc) id).submatrix σ id := by
        ext a b; simp [σ, hf]
      simp only [e, det_permute, mul_left_comm (g _), ← mul_sum, h, mul_zero]
    · obtain ⟨a, b, e, ne⟩ := Function.not_injective_iff.1 hi
      exact sum_eq_zero fun s _ => by rw [det_zero_of_row_eq ne (by ext c; simp [e]), mul_zero]
  simp only [det_rows, mul_sum, mul_left_comm (g _)]
  rw [sum_comm]
  exact sum_eq_zero fun J _ => by rw [← mul_sum, all, mul_zero]

open Classical in
theorem served_le (T : Matrix (Fin R) (Fin N) (MvPolynomial (Fin k) F)) (Q : ℕ) (Mon : Finset (Fin k →₀ ℕ))
    (hM : ∀ (J : Fin Q → Fin R) (I : Fin Q → Fin N), (T.submatrix J I).det.support ⊆ Mon) :
    #{S ∈ powersetCard Q univ | Served T S} ≤ R.choose Q * #Mon := by
  set A := {S ∈ powersetCard Q (univ : Finset (Fin N)) | Served T S}
  have cA (S : A) : #S.1 = Q := (mem_powersetCard.1 (mem_filter.1 S.2).1).2
  let v (S : A) (y : powersetCard Q (univ : Finset (Fin R)) × Mon) : F :=
    (T.submatrix (y.1.1.orderEmbOfFin (mem_powersetCard.1 y.1.2).2) (S.1.orderEmbOfFin (cA S))).det.coeff y.2.1
  have li : LinearIndependent F v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg S'
    obtain ⟨x, hx⟩ := (mem_filter.1 S'.2).2
    have ex (a : Fin Q) := row (T.map (eval x)) (S'.1.orderEmbOfFin (cA S') a) fun D hD =>
      hx D 0 (by rw [hD, mulVec_zero]) _ (orderEmbOfFin_mem _ _ _)
    choose l hl using ex
    have key := minors g (fun S => (T.map (eval x)).submatrix id (S.1.orderEmbOfFin (cA S))) (fun J hJ => by
      have z : ∑ S : A, g S • (T.submatrix (J.orderEmbOfFin hJ) (S.1.orderEmbOfFin (cA S))).det = 0 := by
        ext m
        by_cases hm : m ∈ Mon
        · simpa [v, coeff_sum] using congrFun hg (⟨J, mem_powersetCard.2 ⟨subset_univ _, hJ⟩⟩, ⟨m, hm⟩)
        · rw [coeff_sum]
          exact sum_eq_zero fun S _ => by rw [coeff_smul, notMem_support_iff.1 fun c => hm (hM _ _ c), smul_zero]
      have := congrArg (eval x) z
      simp only [map_sum, smul_eval, RingHom.map_det, map_zero] at this
      exact this) (Matrix.of l)
    have ent (S : A) (a b) : (Matrix.of l * (T.map (eval x)).submatrix id (S.1.orderEmbOfFin (cA S))) a b =
        if S.1.orderEmbOfFin (cA S) b = S'.1.orderEmbOfFin (cA S') a then 1 else 0 := by
      rw [← Pi.single_apply, ← hl a]; simp [mul_apply, vecMul, dotProduct]
    rw [sum_eq_single S'] at key
    · have : Matrix.of l * (T.map (eval x)).submatrix id (S'.1.orderEmbOfFin (cA S')) = 1 := by
        ext a b; rw [ent, one_apply]; simp [eq_comm]
      simpa [this] using key
    · intro S _ ne
      have : ¬ S.1 ⊆ S'.1 := fun s => ne (Subtype.ext (eq_of_subset_of_card_le s (by rw [cA, cA])))
      obtain ⟨i, hi, ni⟩ := not_subset.1 this
      obtain ⟨b, rfl⟩ : i ∈ Set.range (S.1.orderEmbOfFin (cA S)) := by rw [range_orderEmbOfFin]; exact hi
      rw [det_eq_zero_of_column_eq_zero b fun a => by
        rw [ent]; exact ite_eq_right fun e => ni (by rw [e]; exact orderEmbOfFin_mem _ _ _), mul_zero]
    · simp
  simpa using li.fintype_card_le_finrank

open Classical in
/-- Count: entries of total degree ≤ d serve at most C(R,Q) C(k + dQ, dQ) sets of size Q. -/
theorem served_count (T : Matrix (Fin R) (Fin N) (MvPolynomial (Fin k) F)) (d Q : ℕ) (hd : ∀ r i, (T r i).totalDegree ≤ d) :
    #{S ∈ powersetCard Q univ | Served T S} ≤ R.choose Q * (k + d * Q).choose (d * Q) := by
  refine (served_le T Q ((range (d * Q + 1)).biUnion fun n => univ.finsuppAntidiag n) fun J I m hm => ?_).trans
    (Nat.mul_le_mul_left _ (card_biUnion_le.trans_eq ?_))
  · have : (T.submatrix J I).det.totalDegree ≤ d * Q := by
      rw [det_apply]
      refine totalDegree_finsetSum_le fun σ _ => ?_
      have : (∏ i, T.submatrix J I (σ i) i).totalDegree ≤ d * Q :=
        (totalDegree_finsetProd _ _).trans ((sum_le_card_nsmul _ _ d fun i _ => hd _ _).trans_eq (by simp [mul_comm]))
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simpa [h] using this
    exact mem_biUnion.2 ⟨_, mem_range.2 (Nat.lt_succ_of_le ((le_totalDegree hm).trans this)), mem_finsuppAntidiag'.2 ⟨rfl, subset_univ _⟩⟩
  · simp only [card_finsuppAntidiag_nat_eq_multichoose, card_univ, Fintype.card_fin, Nat.sum_range_multichoose]
    rw [add_comm, Nat.choose_symm_add]

open Classical in
/-- Averaging over the clear data u (law w): each S served with chance ≥ 1 - δ. -/
theorem served_avg {U : Type*} [Fintype U] (w : U → ℝ) (w0 : ∀ u, 0 ≤ w u) (w1 : ∑ u, w u = 1)
    (T : U → Matrix (Fin R) (Fin N) (MvPolynomial (Fin k) F)) (d Q : ℕ) (hd : ∀ u r i, (T u r i).totalDegree ≤ d) (δ : ℝ)
    (hS : ∀ S, #S = Q → 1 - δ ≤ ∑ u with Served (T u) S, w u) :
    (1 - δ) * N.choose Q ≤ R.choose Q * (k + d * Q).choose (d * Q) := by
  calc (1 - δ) * N.choose Q = ∑ _S ∈ powersetCard Q (univ : Finset (Fin N)), (1 - δ) := by simp; ring
    _ ≤ ∑ S ∈ powersetCard Q univ, ∑ u with Served (T u) S, w u := sum_le_sum fun S h => hS S (mem_powersetCard.1 h).2
    _ = ∑ u, w u * #{S ∈ powersetCard Q univ | Served (T u) S} := by
      simp only [sum_filter]; rw [sum_comm]
      exact sum_congr rfl fun u _ => by rw [← sum_filter]; simp [mul_comm]
    _ ≤ ∑ u, w u * (R.choose Q * (k + d * Q).choose (d * Q)) :=
      sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (by exact_mod_cast served_count (T u) d Q (hd u)) (w0 u)
    _ = _ := by rw [← sum_mul, w1, one_mul]

theorem choose_ratio (h : R ≤ N) (Q : ℕ) : N ^ Q * R.choose Q ≤ R ^ Q * N.choose Q := by
  have : N ^ Q * R.descFactorial Q ≤ R ^ Q * N.descFactorial Q := by
    induction Q with
    | zero => simp
    | succ q ih =>
      have a : N * (R - q) ≤ R * (N - q) := by
        rw [Nat.mul_sub, Nat.mul_sub, mul_comm N R]; exact Nat.sub_le_sub_left (Nat.mul_le_mul_right _ h) _
      calc _ = N * (R - q) * (N ^ q * R.descFactorial q) := by rw [Nat.descFactorial_succ]; ring
        _ ≤ R * (N - q) * (R ^ q * N.descFactorial q) := Nat.mul_le_mul a ih
        _ = _ := by rw [Nat.descFactorial_succ]; ring
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose, mul_left_comm, mul_left_comm (R ^ Q)] at this
  exact Nat.le_of_mul_le_mul_left this Q.factorial_pos
/-- C(N,Q)/C(R,Q) ≥ (N/R)^Q fails for R > N -/
example : ¬ (2 ^ 2 * Nat.choose 3 2 ≤ 3 ^ 2 * Nat.choose 2 2) := by decide

theorem choose_le_e (a b : ℕ) : (a.choose b : ℝ) ≤ (Real.exp 1 * a / b) ^ b := by
  rcases b.eq_zero_or_pos with rfl | hb
  · simp
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have h1 := Real.pow_div_factorial_le_exp b hb'.le b
  have h2 : Real.exp 1 ^ b = Real.exp b := by rw [← Real.exp_nat_mul, mul_one]
  refine (Nat.choose_le_pow_div b a).trans ?_
  rw [div_pow, mul_pow, h2, le_div_iff₀ (by positivity)]
  calc (a : ℝ) ^ b / b.factorial * b ^ b = b ^ b / b.factorial * a ^ b := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h1 (by positivity)

theorem law (d : ℕ) (δ : ℝ) (h0 : 0 ≤ δ) (hQ : Q ≤ N) (h : (1 - δ) * N.choose Q ≤ R.choose Q * (k + d * Q).choose (d * Q)) :
    (1 - δ) * N ^ Q ≤ (R * (Real.exp 1 * (k + d * Q) / (d * Q)) ^ d) ^ Q := by
  have c := choose_le_e (k + d * Q) (d * Q)
  push_cast at c
  rw [mul_pow, ← pow_mul]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left c (by positivity))
  rcases le_total R N with hR | hR
  · have p : (0 : ℝ) < N.choose Q := by exact_mod_cast Nat.choose_pos hQ
    have r : (N : ℝ) ^ Q * R.choose Q ≤ R ^ Q * N.choose Q := by exact_mod_cast choose_ratio hR Q
    refine le_of_mul_le_mul_right ?_ p
    calc _ = (N : ℝ) ^ Q * ((1 - δ) * N.choose Q) := by ring
      _ ≤ N ^ Q * (R.choose Q * (k + d * Q).choose (d * Q)) := mul_le_mul_of_nonneg_left h (by positivity)
      _ = N ^ Q * R.choose Q * (k + d * Q).choose (d * Q) := by ring
      _ ≤ R ^ Q * N.choose Q * (k + d * Q).choose (d * Q) := mul_le_mul_of_nonneg_right r (by positivity)
      _ = _ := by ring
  · have p : (1 : ℝ) ≤ (k + d * Q).choose (d * Q) := by exact_mod_cast Nat.choose_pos (Nat.le_add_left _ _)
    have r : (N : ℝ) ^ Q ≤ R ^ Q := pow_le_pow_left₀ (by positivity) (by exact_mod_cast hR) _
    have : (0 : ℝ) ≤ N ^ Q := by positivity
    nlinarith

open Classical in
/-- The floor: N (1 - δ)^(1/Q) ≤ R (e (k + dQ)/(dQ))^d, for 1 ≤ Q ≤ N. -/
theorem floor {U : Type*} [Fintype U] (w : U → ℝ) (w0 : ∀ u, 0 ≤ w u) (w1 : ∑ u, w u = 1)
    (T : U → Matrix (Fin R) (Fin N) (MvPolynomial (Fin k) F)) (d Q : ℕ) (hd : ∀ u r i, (T u r i).totalDegree ≤ d) (δ : ℝ)
    (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (q1 : 1 ≤ Q) (hQ : Q ≤ N) (hS : ∀ S, #S = Q → 1 - δ ≤ ∑ u with Served (T u) S, w u) :
    N * (1 - δ) ^ (1 / Q : ℝ) ≤ R * (Real.exp 1 * (k + d * Q) / (d * Q)) ^ d := by
  refine le_of_pow_le_pow_left₀ (n := Q) (by omega) (by positivity) ?_
  rw [mul_pow, one_div, Real.rpow_inv_natCast_pow (by linarith) (by omega), mul_comm]
  exact law d δ h0 hQ (served_avg w w0 w1 T d Q hd δ hS)

/-- The square-root law: a degree-1 box that serves every Q-set has Q N ≤ e R (k + Q). -/
theorem sqrt_law (T : Matrix (Fin R) (Fin N) (MvPolynomial (Fin k) F)) (hd : ∀ r i, (T r i).totalDegree ≤ 1)
    (q1 : 1 ≤ Q) (hQ : Q ≤ N) (hS : ∀ S, #S = Q → Served T S) : (Q : ℝ) * N ≤ Real.exp 1 * (R * (k + Q)) := by
  have := floor (U := Unit) (fun _ => 1) (by simp) (by simp) (fun _ => T) 1 Q (fun _ => hd) 0 le_rfl zero_le_one q1 hQ
    fun S h => by simp [hS S h]
  have q0 : (0 : ℝ) < Q := by exact_mod_cast q1
  simp only [sub_zero, Real.one_rpow, mul_one, Nat.cast_one, one_mul, pow_one, ← mul_div_assoc, le_div_iff₀ q0] at this
  linarith
/-- non-vacuity: the plain selector (R = 1, k = N) serves every single row -/
example (i : Fin N) : Served (F := F) (R := 1) (Matrix.of fun _ j => X j) {i} :=
  ⟨Pi.single i 1, fun D D' h j hj => by
    obtain rfl := mem_singleton.1 hj
    simpa [mulVec, dotProduct, Pi.single_apply] using congrFun h 0⟩

open Classical in
/-- An unserved row: if the reply does not fix D_i for all D, every decoder is right on at most a 1/|F| share of tables. -/
theorem unserved [Fintype F] (A : Matrix (Fin R) (Fin N) F) (i) (h : ∃ D D', A *ᵥ D = A *ᵥ D' ∧ D i ≠ D' i) (dec : (Fin R → F) → F) :
    #{D | dec (A *ᵥ D) = D i} * Fintype.card F ≤ Fintype.card (Fin N → F) := by
  obtain ⟨D, D', e, ne⟩ := h
  have z : A *ᵥ (D - D') = 0 := by rw [mulVec_sub, e, sub_self]
  rw [← card_univ, ← card_product, ← card_univ]
  refine card_le_card_of_injOn (fun y => y.1 + y.2 • (D - D')) (fun _ _ => mem_univ _) ?_
  rintro ⟨x, a⟩ hx ⟨y, b⟩ hy e
  simp only [coe_product, coe_filter, mem_univ, true_and, coe_univ, Set.mem_prod, Set.mem_ofPred_eq, Set.mem_univ, and_true] at hx hy e
  have e1 := congrArg (A *ᵥ ·) e
  simp only [mulVec_add, mulVec_smul, z, smul_zero, add_zero] at e1
  have e2 := congrFun e i
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, ← hx, ← hy, e1, add_right_inj] at e2
  obtain rfl := mul_right_cancel₀ (sub_ne_zero.2 ne) e2
  rw [add_right_cancel e]

end LookupBox.Floor
