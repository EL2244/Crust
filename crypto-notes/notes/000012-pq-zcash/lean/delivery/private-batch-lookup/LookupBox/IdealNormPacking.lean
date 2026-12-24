import Mathlib
/-! The ideal norm bound, the packing bound and the count over the unit t. -/
open Finset Matrix Polynomial
namespace LookupBox.UnitNormCount
variable {n : ℕ}
/-- multiplication by Y in Z[Y]/(Y^(n+1) + 1), on coefficient vectors -/
def sh (z : Fin (n + 1) → ℤ) : Fin (n + 1) → ℤ := Fin.cons (-z (Fin.last n)) (Fin.init z)
def ev {R : Type*} [CommRing R] (w : R) (z : Fin (n + 1) → ℤ) : R := ∑ i, (z i : R) * w ^ (i : ℕ)
section
variable {R : Type*} [CommRing R]
theorem ev_sh (w : R) (hw : w ^ (n + 1) = -1) (z : Fin (n + 1) → ℤ) : ev w (sh z) = w * ev w z := by
  rw [ev, ev, Fin.sum_univ_succ, Fin.sum_univ_castSucc, mul_add, mul_sum, add_comm]
  congr 1
  · exact sum_congr rfl fun i _ => by simp [sh, Fin.init, pow_succ]; ring
  · simp only [sh, Fin.cons_zero, Fin.val_last, Fin.val_zero]; push_cast; linear_combination (-z (Fin.last n) : R) * hw
theorem ev_it (w : R) (hw : w ^ (n + 1) = -1) (z : Fin (n + 1) → ℤ) (c : ℕ) : ev w (sh^[c] z) = w ^ c * ev w z := by
  induction c with
  | zero => simp
  | succ c ih => rw [Function.iterate_succ_apply', ev_sh w hw, ih]; ring
theorem ev_sub (w : R) (z z' : Fin (n + 1) → ℤ) : ev w (z - z') = ev w z - ev w z' := by simp [ev, sub_mul]
theorem ev_zero (w : R) : ev w (0 : Fin (n + 1) → ℤ) = 0 := by simp [ev]
end
theorem sq_it (z : Fin (n + 1) → ℤ) (c : ℕ) : ∑ i, sh^[c] z i ^ 2 = ∑ i, z i ^ 2 := by
  induction c with
  | zero => rfl
  | succ c ih => rw [Function.iterate_succ_apply', ← ih, Fin.sum_univ_succ, Fin.sum_univ_castSucc, add_comm]; simp [sh, Fin.init]
def rot (z : Fin (n + 1) → ℤ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ := of fun c i => sh^[c] z i
theorem det_ne {b : ℕ} (hb : n + 1 = 2 ^ b) (z : Fin (n + 1) → ℤ) (hz : z ≠ 0) : (rot z).det ≠ 0 := by
  obtain ⟨ζ, hζ⟩ : ∃ ζ : ℂ, IsPrimitiveRoot ζ (2 ^ (b + 1)) := ⟨_, Complex.isPrimitiveRoot_exp (2 ^ (b + 1)) (by positivity)⟩
  have h1 : ζ ^ (n + 1) = -1 := (hζ.pow (by positivity) (by rw [hb, pow_succ])).eq_neg_one_of_two_right
  have li := linearIndependent_pow (K := ℚ) ζ
  rw [← cyclotomic_eq_minpoly_rat hζ (by positivity), natDegree_cyclotomic, Nat.totient_prime_pow_succ Nat.prime_two, ← hb,
    show (n + 1) * (2 - 1) = n + 1 by simp] at li
  have ne (x : Fin (n + 1) → ℤ) (h : ev ζ x = 0) : x = 0 := funext fun i => by
    have := Fintype.linearIndependent_iff.1 li (fun i => (x i : ℚ)) (by simpa [ev, Algebra.smul_def] using h) i
    exact_mod_cast this
  intro h
  obtain ⟨x, hx, e⟩ := exists_vecMul_eq_zero_iff.2 h
  have : ev ζ x * ev ζ z = ev ζ (x ᵥ* rot z) := by
    have : ev ζ x * ev ζ z = ∑ c, (x c : ℂ) * ev ζ (sh^[c] z) := by
      rw [ev, sum_mul]; exact sum_congr rfl fun c _ => by rw [ev_it ζ h1, mul_assoc]
    rw [this]; simp only [ev, vecMul, dotProduct, rot, of_apply, mul_sum, sum_mul, Int.cast_sum, Int.cast_mul, mul_assoc]
    exact sum_comm
  rw [e, ev_zero] at this
  exact (mul_eq_zero.1 this).elim (fun h => hx (ne x h)) fun h => hz (ne z h)
theorem hadamard {B : ℕ} (A : Matrix (Fin B) (Fin B) ℝ) : A.det ^ 2 ≤ ∏ c, ∑ i, A c i ^ 2 := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin B)) = B) := ⟨by simp⟩
  let b := EuclideanSpace.basisFun (Fin B) ℝ
  let v : Fin B → EuclideanSpace ℝ (Fin B) := fun c => WithLp.toLp 2 (A c)
  have h := b.toBasis.orientation.abs_volumeForm_apply_le v
  rw [Orientation.volumeForm_robust' _ b, Module.Basis.det_apply, show b.toBasis.toMatrix v = Aᵀ by
    ext i j; simp [Module.Basis.toMatrix_apply, b, v], det_transpose] at h
  rw [← sq_abs]
  refine (pow_le_pow_left₀ (abs_nonneg _) h 2).trans (le_of_eq ?_)
  rw [← prod_pow]; simp [EuclideanSpace.real_norm_sq_eq, v]
variable {q : ℕ} [Fact q.Prime]
theorem dvd_det (om : Fin (n + 1) → ZMod q) (inj : Function.Injective om) (hom : ∀ j, om j ^ (n + 1) = -1) (z : Fin (n + 1) → ℤ)
    (S : Finset (Fin (n + 1))) (hS : ∀ j ∈ S, ev (om j) z = 0) : (q : ℤ) ^ S.card ∣ (rot z).det := by
  let V := vandermonde fun j => ((om j).val : ℤ)
  have hV : ¬ (q : ℤ) ∣ V.det := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← eq_intCast (Int.castRingHom (ZMod q)), RingHom.map_det,
      show (Int.castRingHom (ZMod q)).mapMatrix V = vandermonde om by ext; simp [V, vandermonde]]
    exact det_vandermonde_ne_zero_iff.2 inj
  refine (Nat.prime_iff_prime_int.1 Fact.out).pow_dvd_of_dvd_mul_left _ hV ?_
  have d (j c) : (if j ∈ S then (q : ℤ) else 1) ∣ (V * (rot z)ᵀ) j c := by
    split
    · next h =>
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← mul_zero (om j ^ (c : ℕ)), ← hS j h, ← ev_it _ (hom j)]
      simp [Matrix.mul_apply, V, vandermonde, rot, ev, mul_comm]
    · exact one_dvd _
  choose A hA using d
  rw [← det_transpose (rot z), ← det_mul, show V * (rot z)ᵀ = of fun j c => (if j ∈ S then (q : ℤ) else 1) * of A j c from
    Matrix.ext hA, det_mul_column]
  exact Dvd.dvd.mul_right (by simp) _
/-- Ideal norm bound: z != 0 in Z[Y]/(Y^B + 1), B = 2^b, vanishing on m slots mod q has |z|^(2B) >= q^(2m). -/
theorem ideal_norm {b : ℕ} (hb : n + 1 = 2 ^ b) (om : Fin (n + 1) → ZMod q) (inj : Function.Injective om)
    (hom : ∀ j, om j ^ (n + 1) = -1) (z : Fin (n + 1) → ℤ) (hz : z ≠ 0) (S : Finset (Fin (n + 1))) (hS : ∀ j ∈ S, ev (om j) z = 0) :
    (q : ℤ) ^ (2 * S.card) ≤ (∑ i, z i ^ 2) ^ (n + 1) := by
  have h1 := Int.le_of_dvd (pow_pos (abs_pos.2 (det_ne hb z hz)) 2) (pow_dvd_pow_of_dvd ((dvd_abs _ _).2 (dvd_det om inj hom z S hS)) 2)
  have h2 := hadamard ((Int.castRingHom ℝ).mapMatrix (rot z))
  rw [← RingHom.map_det] at h2
  have h3 : (rot z).det ^ 2 ≤ ∏ c : Fin (n + 1), ∑ i, sh^[c] z i ^ 2 := by
    simp only [RingHom.mapMatrix_apply, map_apply, eq_intCast, rot, of_apply] at h2 ⊢; exact_mod_cast h2
  rw [sq_abs, ← pow_mul, mul_comm] at h1
  simpa [sq_it] using h1.trans h3
/-- Packing: points of a ball of radius rho at pairwise distance over √2 rho number at most dim + 1. -/
theorem packing {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Module.Finite ℝ E] (s : Finset ι) (x : ι → E) (ρ : ℝ)
    (hx : ∀ i ∈ s, ‖x i‖ ≤ ρ) (far : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → √2 * ρ < ‖x i - x j‖) : s.card ≤ Module.finrank ℝ E + 1 := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · simp
  have h0 : 0 ≤ ρ := (norm_nonneg _).trans (hx a ha)
  have neg (i) (hi : i ∈ s) (j) (hj : j ∈ s) (h : i ≠ j) : inner ℝ (x i) (x j) < 0 := by
    have e := norm_sub_sq_real (x i) (x j)
    have f := pow_lt_pow_left₀ (far i hi j hj h) (by positivity) two_ne_zero
    rw [mul_pow, Real.sq_sqrt zero_le_two] at f
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) (hx i hi) 2, pow_le_pow_left₀ (norm_nonneg _) (hx j hj) 2]
  have li := LinearMap.BilinForm.linearIndependent_of_pairwise_le_zero (innerₗ E) (fun y hy => real_inner_self_pos.2 hy)
    (-innerₗ E (x a)) (fun i : s.erase a => x i)
    (fun i => by simpa using neg a ha i (mem_of_mem_erase i.2) (ne_of_mem_erase i.2).symm)
    fun i j h => (neg i (mem_of_mem_erase i.2) j (mem_of_mem_erase j.2) fun e => h (Subtype.ext e)).le
  have := li.fintype_card_le_finrank
  rw [Fintype.card_coe, card_erase_of_mem ha] at this; omega

abbrev V (n : ℕ) := EuclideanSpace ℝ (Fin (n + 1))
noncomputable def vec (z : Fin (n + 1) → ℤ) : V n := WithLp.toLp 2 fun i => (z i : ℝ)
theorem vec_sub (z z' : Fin (n + 1) → ℤ) : vec (z - z') = vec z - vec z' := by ext; simp [vec]
/-- l_j = q^(-j/B) -/
noncomputable def l (q n j : ℕ) : ℝ := (q : ℝ) ^ (-(j : ℝ) / (n + 1 : ℕ))
/-- a nonzero z with at most j nonzero slots has |z/q| >= l_j -/
theorem l_le {b : ℕ} (hb : n + 1 = 2 ^ b) (om : Fin (n + 1) → ZMod q) (inj : Function.Injective om)
    (hom : ∀ j, om j ^ (n + 1) = -1) (z : Fin (n + 1) → ℤ) (hz : z ≠ 0) (A : Finset (Fin (n + 1))) (hA : ∀ i ∉ A, ev (om i) z = 0)
    (j : ℕ) (hj : A.card ≤ j) : l q n j ≤ ‖(q : ℝ)⁻¹ • vec z‖ := by
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast (Fact.out : q.Prime).one_le
  have h := ideal_norm hb om inj hom z hz Aᶜ fun i hi => hA i (mem_compl.1 hi)
  have h1 : ((q : ℝ) ^ Aᶜ.card) ^ 2 ≤ (‖vec z‖ ^ (n + 1)) ^ 2 := by
    rw [← pow_mul, ← pow_mul, mul_comm, mul_comm (n + 1), pow_mul ‖vec z‖, EuclideanSpace.real_norm_sq_eq]
    simp only [vec]; exact_mod_cast h
  have h2 := le_of_pow_le_pow_left₀ two_ne_zero (by positivity) h1
  refine le_of_pow_le_pow_left₀ (Nat.succ_ne_zero n) (norm_nonneg _) ?_
  rw [l, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), div_mul_cancel₀ _ (by positivity), Real.rpow_neg (by positivity),
    Real.rpow_natCast, norm_smul, mul_pow, norm_inv, Real.norm_natCast, inv_pow, le_inv_mul_iff₀ (by positivity),
    mul_inv_le_iff₀ (by positivity)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h2 (by positivity))
  rw [← pow_add]
  exact pow_le_pow_right₀ hq (by rw [card_compl, Fintype.card_fin]; omega)
/-- Coset count: if d is nonzero on the slots K, then for ANY shift o at most (B+1)(q-1)^(B-|K|) unit vectors t put a point of
    (ptd + o + qR')/q within rho of -nu (|K| = 1: two units under one test). -/
theorem count_coset {b : ℕ} (hb : n + 1 = 2 ^ b) (om : Fin (n + 1) → ZMod q) (inj : Function.Injective om)
    (hom : ∀ j, om j ^ (n + 1) = -1) (p : ZMod q) (hp : p ≠ 0) (d o : Fin (n + 1) → ZMod q) (K : Finset (Fin (n + 1)))
    (hK : ∀ i ∈ K, d i ≠ 0) (ν : V n) (ρ : ℝ) (h2 : √2 * ρ < l q n K.card) (s : Finset (Fin (n + 1) → ZMod q))
    (hs : ∀ t ∈ s, (∀ i, t i ≠ 0) ∧ ∃ z : Fin (n + 1) → ℤ, (∀ i, ev (om i) z = p * t i * d i + o i) ∧ ‖(q : ℝ)⁻¹ • vec z + ν‖ ≤ ρ) :
    s.card * (q - 1) ^ K.card ≤ (n + 2) * (q - 1) ^ (n + 1) := by
  classical
  choose! u z hz hρ using hs
  have := card_le_mul_card_image_of_maps_to (f := fun (t : Fin (n + 1) → ZMod q) i => if i ∈ K then 0 else t i) (s := s)
    (t := Fintype.piFinset fun i => if i ∈ K then {0} else univ.erase 0)
    (fun t ht => Fintype.mem_piFinset.2 fun i => by split <;> simp [u t ht i]) (n + 2) fun y _ => by
      refine (packing _ (fun t => (q : ℝ)⁻¹ • vec (z t) + ν) ρ (fun t ht => hρ t (mem_filter.1 ht).1) fun t ht t' ht' ne => ?_).trans
        (by simp)
      obtain ⟨ht, e⟩ := mem_filter.1 ht; obtain ⟨ht', e'⟩ := mem_filter.1 ht'
      have off (i) (hi : i ∉ K) : t i = t' i := by simpa [hi] using congrFun (e.trans e'.symm) i
      rw [add_sub_add_right_eq_sub, ← smul_sub, ← vec_sub]
      refine h2.trans_le (l_le hb om inj hom _ (fun h0 => ne (funext fun i => ?_)) K
        (fun i hi => by rw [ev_sub, hz t ht, hz t' ht', off i hi, sub_self]) _ le_rfl)
      by_cases hi : i ∈ K
      · have := hz t ht i
        rw [sub_eq_zero.1 h0, hz t' ht'] at this
        exact (mul_left_cancel₀ hp (mul_right_cancel₀ (hK i hi) (add_right_cancel this))).symm
      · exact off i hi
  refine (Nat.mul_le_mul_right _ this).trans (le_of_eq ?_)
  have e : (univ.filter (· ∉ K)).card + K.card = n + 1 := by
    rw [filter_notMem_eq_sdiff, card_sdiff_add_card_eq_card (subset_univ _), card_univ, Fintype.card_fin]
  rw [Fintype.card_piFinset, mul_assoc]
  simp only [apply_ite card, card_singleton, card_erase_of_mem (mem_univ _), card_univ, ZMod.card, prod_ite, prod_const, one_pow,
    one_mul, ← pow_add, e]
/-- Count, slot form: for a wrong offset d, at most (B+1)(q-1)^(B-k) unit vectors t put a point of (ptd + qR')/q within rho of -nu. -/
theorem count_slots {b : ℕ} (hb : n + 1 = 2 ^ b) (om : Fin (n + 1) → ZMod q) (inj : Function.Injective om)
    (hom : ∀ j, om j ^ (n + 1) = -1) (p : ZMod q) (hp : p ≠ 0) (d : Fin (n + 1) → ZMod q) (hd : d ≠ 0) (ν : V n) (tn ρ : ℝ)
    (hν : ‖ν‖ ≤ tn) (k : ℕ) (h1 : ρ + tn < l q n (k - 1)) (h2 : √2 * ρ < l q n k) (s : Finset (Fin (n + 1) → ZMod q))
    (hs : ∀ t ∈ s, (∀ i, t i ≠ 0) ∧ ∃ z : Fin (n + 1) → ℤ, (∀ i, ev (om i) z = p * t i * d i) ∧ ‖(q : ℝ)⁻¹ • vec z + ν‖ ≤ ρ) :
    s.card * (q - 1) ^ k ≤ (n + 2) * (q - 1) ^ (n + 1) := by
  classical
  by_cases c : (univ.filter (d · ≠ 0)).card < k
  · rw [eq_empty_of_forall_notMem (s := s) fun t ht => ?_]; · simp
    obtain ⟨u, z, hz, hρ⟩ := hs t ht
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hd
    have := l_le hb om inj hom z (fun e => mul_ne_zero (mul_ne_zero hp (u i)) hi (by rw [← hz, e, ev_zero])) _
      (fun i hi => by rw [hz, show d i = 0 by simpa using hi, mul_zero]) (k - 1) (Nat.le_sub_one_of_lt c)
    have := norm_sub_le ((q : ℝ)⁻¹ • vec z + ν) ν
    rw [add_sub_cancel_right] at this
    linarith
  obtain ⟨K, hK, rfl⟩ := exists_subset_card_eq (not_lt.1 c)
  exact count_coset hb om inj hom p hp d 0 K (fun i h => (mem_filter.1 (hK h)).2) ν ρ h2 s (by simpa using hs)

/-! ## the ring R'_q = Z_q[Y]/(Y^B + 1) -/
abbrev Rq (q n : ℕ) := AdjoinRoot (X ^ (n + 1) + 1 : (ZMod q)[X])
noncomputable def Y (q n : ℕ) : Rq q n := AdjoinRoot.root _
theorem slots_exist (hq : 2 * (n + 1) ∣ q - 1) :
    ∃ om : Fin (n + 1) → ZMod q, Function.Injective om ∧ ∀ j, om j ^ (n + 1) = -1 := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod q)ˣ)
  rw [Nat.card_eq_fintype_card, ZMod.card_units] at hg
  obtain ⟨c, hc⟩ := hq
  have h0 : 0 < q - 1 := Nat.sub_pos_of_lt (Fact.out : q.Prime).one_lt
  have hz : IsPrimitiveRoot ((g : ZMod q) ^ c) (2 * (n + 1)) :=
    (IsPrimitiveRoot.coe_units_iff.2 (hg ▸ IsPrimitiveRoot.orderOf g)).pow h0 (by rw [hc, mul_comm])
  have h1 := (hz.pow (by positivity) (mul_comm 2 _)).eq_neg_one_of_two_right
  refine ⟨fun j => ((g : ZMod q) ^ c) ^ (2 * (j : ℕ) + 1), fun i j e => Fin.ext ?_, fun j => ?_⟩
  · have := hz.pow_inj (by omega) (by omega) e; omega
  · rw [← pow_mul, mul_comm, pow_mul, h1, Odd.neg_one_pow ⟨j, rfl⟩]
theorem monic' : (X ^ (n + 1) + 1 : (ZMod q)[X]).Monic := monic_X_pow_add_C 1 (Nat.succ_ne_zero n)
instance : Finite (Rq q n) := have := (AdjoinRoot.powerBasis' (monic' (q := q) (n := n))).finite; Module.finite_of_finite (ZMod q)
/-- CRT: R'_q is the product of B slots, Y going to the roots -/
theorem crt (om : Fin (n + 1) → ZMod q) (inj : Function.Injective om) (hom : ∀ j, om j ^ (n + 1) = -1) :
    ∃ σ : Rq q n ≃+* (Fin (n + 1) → ZMod q), σ (Y q n) = om := by
  let σ : Rq q n →+* (Fin (n + 1) → ZMod q) := RingHom.pi fun i => AdjoinRoot.lift (RingHom.id _) (om i) (by simp [hom i])
  have deg : (X ^ (n + 1) + 1 : (ZMod q)[X]).natDegree = n + 1 := natDegree_X_pow_add_C (r := 1)
  have i : Function.Injective σ := (injective_iff_map_eq_zero σ).2 fun x hx => by
    obtain ⟨r, rfl⟩ := AdjoinRoot.mk_surjective x
    rw [AdjoinRoot.mk_eq_zero, ← modByMonic_eq_zero_iff_dvd monic']
    refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ inj (fun i => ?_) ?_
    · have := congrFun hx i
      have e := congrArg (eval (om i)) (modByMonic_add_div r (X ^ (n + 1) + 1 : (ZMod q)[X]))
      simp only [σ, RingHom.pi_apply, AdjoinRoot.lift_mk, eval₂_id, Pi.zero_apply] at this
      simpa [hom i, this] using e
    · have := natDegree_modByMonic_lt r (monic' (q := q) (n := n)) fun e => by rw [e] at deg; simp at deg
      rw [deg] at this; simpa using this
  have := (AdjoinRoot.powerBasis' (monic' (q := q) (n := n))).finite
  refine ⟨RingEquiv.ofBijective σ (i.bijective_of_nat_card_le (le_of_eq ?_)), funext fun j => by simp [σ, Y]⟩
  rw [Module.natCard_eq_pow_finrank (K := ZMod q) (V := Rq q n), (AdjoinRoot.powerBasis' monic').finrank, AdjoinRoot.powerBasis'_dim, deg]
  simp
/-- Count, ring form: t uniform in R'_q^* meets the event with chance at most (B + 1)/(q - 1)^k. -/
theorem count {b : ℕ} (hb : n + 1 = 2 ^ b) (hq : 2 * (n + 1) ∣ q - 1) (p : ℤ) (hp : ¬ (q : ℤ) ∣ p) (d : Rq q n) (hd : d ≠ 0) (ν : V n)
    (tn ρ : ℝ) (hν : ‖ν‖ ≤ tn) (k : ℕ) (h1 : ρ + tn < l q n (k - 1)) (h2 : √2 * ρ < l q n k) (s : Finset (Rq q n)ˣ)
    (hs : ∀ t ∈ s, ∃ z : Fin (n + 1) → ℤ, ev (Y q n) z = p * (t * d) ∧ ‖(q : ℝ)⁻¹ • vec z + ν‖ ≤ ρ) :
    s.card * (q - 1) ^ k ≤ (n + 2) * Nat.card (Rq q n)ˣ := by
  classical
  obtain ⟨om, inj, hom⟩ := slots_exist hq
  obtain ⟨σ, hσ⟩ := crt om inj hom
  rw [Nat.card_congr ((Units.mapEquiv σ.toMulEquiv).trans MulEquiv.piUnits).toEquiv, Nat.card_pi,
    ← card_image_of_injective s (f := fun t : (Rq q n)ˣ => σ t) (σ.injective.comp Units.val_injective)]
  simp only [Nat.card_eq_fintype_card, ZMod.card_units, prod_const, card_univ, Fintype.card_fin]
  refine count_slots hb om inj hom p (by rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]) (σ d) (by simpa) ν tn ρ hν k h1 h2 _ fun t ht => ?_
  obtain ⟨t, h', rfl⟩ := mem_image.1 ht
  obtain ⟨z, e, h⟩ := hs t h'
  refine ⟨fun i => ((t.isUnit.map σ).map (Pi.evalRingHom _ i)).ne_zero, z, fun i => ?_, h⟩
  have := congrFun (congrArg σ e) i
  simpa [ev, hσ, mul_assoc] using this

/-! ## Dec -/
/-- the test of one R'-component -/
def Acc (th : ℝ) (v : V n) : Prop := ‖v - vec fun i => round (v i)‖ ≤ th
/-- On the true reply v = Mm + nu + eta mod p: q = q'P, y any lift of t b = M w~ mod q', eps the rounding of qm/p. -/
theorem true_phase {Co U S : Type*} [Fintype U] [Fintype S] (q' P p : ℤ) (hq : q' ≠ 0) (hP : P ≠ 0) (M : Matrix Co U ℤ) (W : Matrix U S ℤ)
    (E C : Matrix Co S ℤ) (hM : ∀ c j, (M * W) c j ≡ (C + E) c j [ZMOD q' * P]) (s : S → ℤ) (e m μ w w' r : U → ℤ) (ε : U → ℝ)
    (hμ : ∀ u, (p : ℝ) * μ u = q' * P * m u + p * ε u) (hw : ∀ u, w u ≡ (W *ᵥ s) u + e u + μ u [ZMOD q' * P]) (hr : ∀ u, w u = P * w' u + r u)
    (c : Co) (y : ℤ) (hy : y ≡ (M *ᵥ w') c [ZMOD q']) :
    ∃ k : ℤ, (p : ℝ) * (y / q' - (C *ᵥ s) c / (q' * P)) = ((M *ᵥ m) c + p * k : ℤ) + -(p / (q' * P) : ℝ) * (M *ᵥ r) c +
      p / (q' * P) * ((E *ᵥ s) c + ∑ u, M c u * (e u + ε u)) := by
  have a : (M *ᵥ w) c ≡ (M *ᵥ (W *ᵥ s + e + μ)) c [ZMOD q' * P] := Int.ModEq.sum fun u _ => (hw u).mul_left _
  have b : ((M * W) *ᵥ s) c ≡ ((C + E) *ᵥ s) c [ZMOD q' * P] := Int.ModEq.sum fun j _ => (hM c j).mul_right _
  rw [mulVec_add, mulVec_add, mulVec_mulVec, show w = P • w' + r from funext hr, mulVec_add, mulVec_smul] at a
  rw [add_mulVec] at b
  obtain ⟨k1, a⟩ := a.dvd; obtain ⟨k2, b⟩ := b.dvd; obtain ⟨k3, d⟩ := hy.dvd
  have f : (p : ℝ) * (M *ᵥ μ) c = q' * P * (M *ᵥ m) c + p * ∑ u, M c u * ε u := by
    simp only [mulVec, dotProduct, Int.cast_sum, Int.cast_mul, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun u _ => by linear_combination (M c u : ℝ) * hμ u
  have g : ∑ u, (M c u : ℝ) * (e u + ε u) = (M *ᵥ e) c + ∑ u, M c u * ε u := by
    simp only [mulVec, dotProduct, Int.cast_sum, Int.cast_mul, mul_add, sum_add_distrib]
  have a := congrArg ((↑) : ℤ → ℝ) a; have b := congrArg ((↑) : ℤ → ℝ) b; have d := congrArg ((↑) : ℤ → ℝ) d
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at a b
  have hq : (q' : ℝ) ≠ 0 := by exact_mod_cast hq
  have hP : (P : ℝ) ≠ 0 := by exact_mod_cast hP
  refine ⟨-(k1 + k2 + k3), ?_⟩
  rw [g]; push_cast at a b d ⊢; field_simp
  linear_combination f - p * a - p * b - p * P * d
/-- t b = M w~ for a map that is linear over R'_q -/
theorem unmask {R Co U : Type*} [CommRing R] [Fintype U] (M : Matrix Co U R) (t : Rˣ) (w : U → R) : t • M *ᵥ (t⁻¹ • w) = M *ᵥ w := by
  rw [mulVec_smul, smul_inv_smul]
/-- The true reply is accepted and decodes. -/
theorem true_ok (m : Fin (n + 1) → ℤ) (ν η : V n) (tn ts : ℝ) (hν : ‖ν‖ ≤ tn) (hη : ‖η‖ ≤ ts) (h : tn + ts < 1 / 2) :
    Acc (tn + ts) (vec m + ν + η) ∧ ∀ i, round ((vec m + ν + η) i) = m i := by
  have a : ‖ν + η‖ ≤ tn + ts := (norm_add_le _ _).trans (add_le_add hν hη)
  have r (i) : round ((vec m + ν + η) i) = m i := by
    have := abs_le.1 ((PiLp.norm_apply_le (ν + η) i).trans a)
    rw [add_assoc, PiLp.add_apply, show vec m i = (m i : ℝ) from rfl, round_intCast_add, round_eq_zero_iff.2 ⟨by linarith, by linarith⟩, add_zero]
  exact ⟨by rw [Acc, funext r, add_assoc, add_sub_cancel_left]; exact a, r⟩
/-- A reply off by d (delta any lift of t d) that passes gives a point of (ptd + qR')/q within th + ts of -nu. -/
theorem wrong_event (p : ℤ) (x : Rq q n) (δ m : Fin (n + 1) → ℤ) (hδ : ev (Y q n) δ = x) (ν η : V n) (th ts : ℝ) (hη : ‖η‖ ≤ ts)
    (h : Acc th (vec m + ν + η + ((p : ℝ) / q) • vec δ)) :
    ∃ z : Fin (n + 1) → ℤ, ev (Y q n) z = p * x ∧ ‖(q : ℝ)⁻¹ • vec z + ν‖ ≤ th + ts := by
  rw [Acc] at h
  generalize (fun i => round ((vec m + ν + η + ((p : ℝ) / q) • vec δ) i)) = a at h
  have hq : (q : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : q.Prime).ne_zero
  refine ⟨fun i => p * δ i + q * (m i - a i), ?_, ?_⟩
  · have : (q : Rq q n) = 0 := by rw [← map_natCast (algebraMap (ZMod q) (Rq q n)), ZMod.natCast_self, map_zero]
    rw [← hδ]; simp [ev, this, mul_sum, mul_assoc]
  · refine le_trans (le_of_eq (congrArg _ ?_)) ((norm_sub_le _ η).trans (add_le_add h hη))
    ext i; simp [vec]; field_simp; ring
/-- Counting step: over uniform (w~, t), for offsets A j and components (so nu) chosen from the upload w~/t in Qr tries,
    a wrong reply passes with chance at most Qr (B + 1)/(q - 1)^k, under the two conditions in the hypotheses. -/
theorem unit_check {U : Type*} [Fintype U] {b : ℕ} (hb : n + 1 = 2 ^ b) (hq : 2 * (n + 1) ∣ q - 1) (p : ℤ) (hp : ¬ (q : ℤ) ∣ p) (tn ts th : ℝ)
    (hth : th = tn + ts) (k : ℕ) (h1 : 2 * th < l q n (k - 1)) (h2 : √2 * (th + ts) < l q n k) (Qr : ℕ)
    (A : Fin Qr → (U → Rq q n) → Rq q n) (ν : Fin Qr → (U → Rq q n) → V n) (hν : ∀ j x, ‖ν j x‖ ≤ tn)
    (s : Finset ((U → Rq q n) × (Rq q n)ˣ)) (hs : ∀ c ∈ s, ∃ j, A j (c.2⁻¹ • c.1) ≠ 0 ∧ ∃ (δ m : Fin (n + 1) → ℤ) (η : V n),
      ev (Y q n) δ = c.2 * A j (c.2⁻¹ • c.1) ∧ ‖η‖ ≤ ts ∧ Acc th (vec m + ν j (c.2⁻¹ • c.1) + η + ((p : ℝ) / q) • vec δ)) :
    s.card * (q - 1) ^ k ≤ Qr * (n + 2) * Nat.card ((U → Rq q n) × (Rq q n)ˣ) := by
  classical
  have := Fintype.ofFinite (Rq q n)
  rcases s.eq_empty_or_nonempty with rfl | ⟨c0, hc0⟩
  · simp
  have : Nonempty (Fin Qr) := ⟨(hs c0 hc0).choose⟩
  choose! j hd δ m η hs using hs
  rw [card_eq_sum_card_fiberwise (f := fun c => (j c, c.2⁻¹ • c.1)) (t := univ) fun _ _ => mem_univ _, sum_mul]
  refine (sum_le_card_nsmul _ _ ((n + 2) * Nat.card (Rq q n)ˣ) fun y _ => ?_).trans (le_of_eq (by simp; ring))
  by_cases hy : A y.1 y.2 = 0
  · rw [filter_eq_empty_iff.2 fun c hc e => hd c hc (by subst e; exact hy)]; simp
  rw [← card_image_of_injOn (f := Prod.snd) fun c hc c' hc' e => Prod.ext (by
    have := congrArg Prod.snd ((mem_filter.1 hc).2.trans (mem_filter.1 hc').2.symm)
    rw [e] at this; exact MulAction.injective _ this) e]
  refine count hb hq p hp _ hy (ν y.1 y.2) tn (th + ts) (hν _ _) k (by linarith) h2 _ fun t ht => ?_
  obtain ⟨c, hc, rfl⟩ := mem_image.1 ht
  obtain ⟨h, rfl⟩ := mem_filter.1 hc
  exact wrong_event p _ _ _ (hs c h).1 _ _ _ _ (hs c h).2.1 (hs c h).2.2
/-- w = P w~ + r, r in any window of P values: uniform w mod q'P makes (w~ mod q', r) uniform and independent. -/
theorem split (q' P : ℕ) [NeZero (q' * P)] (c : ZMod (q' * P)) :
    Function.Bijective fun x : Fin q' × Fin P => ((P * x.1 + x.2 : ℕ) : ZMod (q' * P)) - c := by
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun x y e => finProdFinEquiv.injective (Fin.ext ?_), by simp⟩
  have := (ZMod.natCast_eq_natCast_iff' _ _ _).1 (sub_left_injective e)
  rw [add_comm, add_comm (P * _)] at this
  exact (Nat.mod_eq_of_lt (finProdFinEquiv x).2).symm.trans (this.trans (Nat.mod_eq_of_lt (finProdFinEquiv y).2))
/-- power form of the conditions -/
theorem lt_l (q n j : ℕ) (hq : 0 < q) (a : ℝ) (h : a ^ (n + 1) * q ^ j < 1) : a < l q n j := by
  refine lt_of_pow_lt_pow_left₀ (n + 1) (by unfold l; positivity) ?_
  rw [l, ← Real.rpow_natCast ((q : ℝ) ^ _), ← Real.rpow_mul (by positivity), div_mul_cancel₀ _ (by positivity), Real.rpow_neg (by positivity),
    Real.rpow_natCast, ← one_div, lt_div_iff₀ (by positivity)]
  exact h
end LookupBox.UnitNormCount
