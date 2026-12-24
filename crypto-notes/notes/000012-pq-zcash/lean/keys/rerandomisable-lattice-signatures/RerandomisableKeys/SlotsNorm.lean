import RerandomisableKeys.SlotsRing
/-! Lemma 2: a nonzero vector that vanishes on s slots is long. -/
namespace EitherOrderSigning.ManyMessageSet.Slots
open DecisionTreeGames Classical Finset Matrix
/-- multiplication by a in Z[X]/(X ^ 256 + 1) -/
def mulM (a : Fin 256 → ℤ) : Matrix (Fin 256) (Fin 256) ℤ := fun i k => (if k ≤ i then 1 else -1) * a (i - k)
theorem mulM_eval {R : Type} [CommRing R] {ζ : R} (h : ζ ^ 256 = -1) (a k) :
    ∑ i, (mulM a i k : R) * ζ ^ i.val = (∑ i, a i * ζ ^ i.val) * ζ ^ k.val := by
  rw [sum_mul, ← Equiv.sum_comp (Equiv.addRight k)]
  refine sum_congr rfl fun i _ => ?_
  simp only [mulM, Equiv.coe_addRight, add_sub_cancel_right, mul_assoc, ← pow_add]
  split_ifs with l
  · rw [show (i + k).val = i + k by rw [Fin.le_def] at l; rw [Fin.val_add] at *; omega]; simp [l]
  · rw [show i.val + k = (i + k).val + 256 by rw [Fin.le_def] at l; rw [Fin.val_add] at *; omega, pow_add, h]; simp [l]
theorem mulVec_eval {R : Type} [CommRing R] {ζ : R} (h : ζ ^ 256 = -1) (a v) :
    ∑ i, ((mulM a *ᵥ v) i : R) * ζ ^ i.val = (∑ i, a i * ζ ^ i.val) * ∑ i, v i * ζ ^ i.val := by
  rw [mul_sum]
  simp only [mul_left_comm _ (v _ : R), ← mulM_eval h, mul_sum, mulVec, dotProduct, Int.cast_sum, Int.cast_mul, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun k _ => sum_congr rfl fun i _ => by ring
theorem mulM_row (a i) : ∑ k, mulM a i k ^ 2 = ∑ k, a k ^ 2 := by
  rw [← Equiv.sum_comp (Equiv.subLeft i) fun k => a k ^ 2]
  exact sum_congr rfl fun k _ => by unfold mulM; split_ifs <;> simp
/-- X ^ 256 + 1 is irreducible, so the ring is a domain -/
theorem det_ne {a} (h : a ≠ 0) : (mulM a).det ≠ 0 := by
  have p := Complex.isPrimitiveRoot_exp 512 (by norm_num)
  generalize Complex.exp _ = ζ at p
  have d : (minpoly ℚ ζ).natDegree = 256 := by
    rw [← Polynomial.cyclotomic_eq_minpoly_rat p (by norm_num), Polynomial.natDegree_cyclotomic]; decide +kernel
  have l : LinearIndependent ℚ fun i : Fin 256 => ζ ^ i.val := d ▸ linearIndependent_pow ζ
  have z (v : Fin 256 → ℤ) (e : ∑ i, v i * ζ ^ i.val = 0) : v = 0 := funext fun i => by
    exact_mod_cast Fintype.linearIndependent_iff.1 l (fun i => v i) (by simpa [Algebra.smul_def] using e) i
  rw [Ne, ← exists_mulVec_eq_zero_iff]
  rintro ⟨v, v0, e⟩
  have := mulVec_eval ((p.pow (by norm_num) (show 512 = 256 * 2 by norm_num)).eq_neg_one_of_two_right) a v
  simp only [e, Pi.zero_apply, Int.cast_zero, zero_mul, sum_const_zero] at this
  exact (mul_eq_zero.1 this.symm).elim (h <| z _ ·) (v0 <| z _ ·)
theorem vand_ne : (vandermonde ω).det ≠ 0 := det_vandermonde_ne_zero_iff.2 ω_inj
theorem pow_dvd_det {a} {S : Finset (Fin 256)} (z : ∀ s ∈ S, slotOf a s = 0) : (q : ℤ) ^ S.card ∣ (mulM a).det := by
  let W : Matrix (Fin 256) (Fin 256) ℤ := (vandermonde ω).map ZMod.cast
  have w : (Int.castRingHom Fq).mapMatrix W = vandermonde ω := by ext; simp [W]
  have c : IsCoprime (q : ℤ) W.det := (Nat.prime_iff_prime_int.1 Fact.out).coprime_iff_not_dvd.2 fun h =>
    vand_ne (by rw [← w, ← RingHom.map_det, eq_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd]; exact h)
  have r (s k) : ∃ x, (W * mulM a) s k = (if s ∈ S then (q : ℤ) else 1) * x := by
    split_ifs with h
    · refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 ?_
      have := mulM_eval (ω_256 s) a k
      rw [show (∑ i, a i * ω s ^ i.val) = 0 from z s h, zero_mul] at this
      simpa [mul_apply, W, mul_comm] using this
    · exact ⟨_, (one_mul _).symm⟩
  choose x hx using r
  refine c.pow_left.dvd_of_dvd_mul_left ⟨(of x).det, ?_⟩
  rw [← det_mul, show W * mulM a = diagonal (fun s => if s ∈ S then (q : ℤ) else 1) * of x by ext; simp [hx], det_mul, det_diagonal]
  simp [prod_ite]
/-- Hadamard's inequality for rows of one length, by the means of the eigenvalues -/
theorem det_sq_le (M : Matrix (Fin 256) (Fin 256) ℝ) {U} (h : ∀ i, ∑ k, M i k ^ 2 = U) : M.det ^ 2 ≤ U ^ 256 := by
  have p := posSemidef_self_mul_conjTranspose M
  have d := p.isHermitian.det_eq_prod_eigenvalues
  have t := p.isHermitian.trace_eq_sum_eigenvalues
  have g := Real.geom_mean_le_arith_mean univ (fun _ => 1) p.isHermitian.eigenvalues (by simp) (by simp) fun i _ => p.eigenvalues_nonneg i
  simp only [RCLike.ofReal_real_eq_id, id] at d t
  simp only [Real.rpow_one, one_mul, ← d, ← t] at g
  simp [trace, mul_apply, ← sq, h] at g
  calc _ = ((M.det ^ 2) ^ (256 : ℝ)⁻¹) ^ 256 := (Real.rpow_inv_natCast_pow (n := 256) (sq_nonneg _) (by norm_num)).symm
    _ ≤ _ := pow_le_pow_left₀ (Real.rpow_nonneg (sq_nonneg _) _) g _
theorem norm_ge {a} {S : Finset (Fin 256)} (h : a ≠ 0) (z : ∀ s ∈ S, slotOf a s = 0) : (q : ℤ) ^ S.card ≤ (∑ i, a i ^ 2) ^ 128 := by
  have l := det_sq_le ((Int.castRingHom ℝ).mapMatrix (mulM a)) (U := (∑ i, a i ^ 2 : ℤ)) fun i => by simp [← mulM_row a i]
  rw [← RingHom.map_det, eq_intCast] at l
  refine (Int.le_of_dvd (abs_pos.2 (det_ne h)) ((dvd_abs _ _).2 (pow_dvd_det z))).trans (abs_le_of_sq_le_sq' ?_ (by positivity)|> abs_le.2)
  rw [← pow_mul]; exact_mod_cast l
theorem short_zero {a : Fin 256 → ℤ} {m : ℕ} (h : ∀ i, |a i| ≤ m) {S : Finset (Fin 256)} (z : ∀ s ∈ S, slotOf a s = 0) (c : (256 * m ^ 2) ^ 128 < q ^ S.card) : a = 0 := by
  by_contra n
  have : ∑ i, a i ^ 2 ≤ 256 * m ^ 2 := by simpa using sum_le_card_nsmul univ _ _ fun i _ => sq_le_sq' (abs_le.1 (h i)).1 (abs_le.1 (h i)).2
  exact ((norm_ge n z).trans (pow_le_pow_left₀ (by positivity) this _)).not_gt (by exact_mod_cast c)
theorem many_slots (a : Fin 256 → ℤ) (h : ∀ i, |a i| ≤ 383) (S : Finset (Fin 256)) (z : ∀ s ∈ S, slotOf a s = 0) (c : 140 < S.card) : a = 0 :=
  short_zero (m := 383) h z (lt_of_lt_of_le (by decide +kernel) (Nat.pow_le_pow_right (by decide) c))
#print axioms many_slots
end EitherOrderSigning.ManyMessageSet.Slots
