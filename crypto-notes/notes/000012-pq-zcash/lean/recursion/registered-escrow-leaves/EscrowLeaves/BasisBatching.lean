import Mathlib
open Polynomial Finset
namespace BinaryTwoChallenge

/-- basis batching: a beta-combination of base-field errors vanishes iff every error does -/
theorem batch {B K σ : Type*} [Field B] [Field K] [Algebra B K] [Fintype σ]
    (β : Module.Basis σ B K) (e : σ → B) :
    ∑ u, β u * algebraMap B K (e u) = 0 ↔ ∀ u, e u = 0 := by
  have h : ∑ u, β u * algebraMap B K (e u) = ∑ u, e u • β u := by
    simp [Algebra.smul_def, mul_comm]
  rw [h]
  constructor
  · exact Fintype.linearIndependent_iff.1 β.linearIndependent e
  · intro h; simp [h]

/-- the batched gate polynomial: sum_u beta_u * (gate u), gate u with base-field coefficients -/
noncomputable def batched {B K σ V : Type*} [Field B] [Field K] [Algebra B K] [Fintype σ]
    (β : Module.Basis σ B K) (g : σ → MvPolynomial V B) : MvPolynomial V K :=
  ∑ u, MvPolynomial.C (β u) * MvPolynomial.map (algebraMap B K) (g u)

theorem batched_iff {B K σ V : Type*} [Field B] [Field K] [Algebra B K] [Fintype σ]
    (β : Module.Basis σ B K) (g : σ → MvPolynomial V B) (w : V → B) :
    MvPolynomial.aeval (fun v => algebraMap B K (w v)) (batched β g) = 0 ↔
      ∀ u, MvPolynomial.eval w (g u) = 0 := by
  rw [← batch β]
  have : ∀ u, MvPolynomial.aeval (fun v => algebraMap B K (w v))
      (MvPolynomial.map (algebraMap B K) (g u)) = algebraMap B K (MvPolynomial.eval w (g u)) := by
    intro u
    rw [MvPolynomial.aeval_map_algebraMap]
    exact MvPolynomial.aeval_algebraMap_apply K w (g u)
  simp only [batched, map_sum, map_mul, this]
  simp

theorem batched_deg {B K σ V : Type*} [Field B] [Field K] [Algebra B K] [Fintype σ]
    (β : Module.Basis σ B K) (g : σ → MvPolynomial V B) (d : ℕ) (h : ∀ u, (g u).totalDegree ≤ d) :
    (batched β g).totalDegree ≤ d := by
  refine MvPolynomial.totalDegree_finsetSum_le fun u _ => ?_
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  refine le_trans ?_ (h u)
  exact Finset.sup_mono (MvPolynomial.support_map_subset _ _)

theorem eq_on {K R : Type*} [Field K] [Field R] (φ : K →+* R) (S : Finset K) (f g : R[X])
    (hf : f.natDegree < S.card) (hg : g.natDegree < S.card)
    (h : ∀ x ∈ S, f.eval (φ x) = g.eval (φ x)) : f = g := by
  classical
  refine eq_of_degrees_lt_of_eval_index_eq S (v := φ) φ.injective.injOn ?_ ?_ h
  · exact degree_le_natDegree.trans_lt (by exact_mod_cast hf)
  · exact degree_le_natDegree.trans_lt (by exact_mod_cast hg)

theorem nd_sum {R ι : Type*} [Field R] (s : Finset ι) (f : ι → R[X]) (n : ℕ) (hn : 0 < n)
    (h : ∀ i ∈ s, (f i).natDegree < n) : (∑ i ∈ s, f i).natDegree < n := by
  have := natDegree_sum_le_of_forall_le s f (n := n - 1) (fun i hi => by have := h i hi; omega)
  omega

/-- Laurent reading: a linear check that holds on k+P points holds coefficientwise at 0..k-1 -/
theorem coef {K R ι : Type*} [Field K] [Field R] [Fintype ι] (φ : K →+* R) (S : Finset K)
    (k P : ℕ) (hS : k + P ≤ S.card) (c : ℕ → R) (a : ι → R) (p : ι → K[X]) (U : ι → K → K)
    (hp : ∀ i, (p i).natDegree < k + P) (hU : ∀ i, ∀ x ∈ S, (p i).eval x = x ^ P * U i x)
    (hc : ∀ x ∈ S, ∑ q ∈ range k, φ x ^ q * c q = ∑ i, a i * φ (U i x)) :
    ∀ q < k, c q = ∑ i, a i * φ ((p i).coeff (P + q)) := by
  intro q hq
  have key : (∑ j ∈ range k, monomial (P + j) (c j) : R[X]) = ∑ i, C (a i) * (p i).map φ := by
    refine eq_on φ S _ _ ?_ ?_ ?_
    · refine lt_of_lt_of_le (nd_sum _ _ (k + P) (by omega) fun j hj => ?_) hS
      have := natDegree_monomial_le (c j) (m := P + j)
      have := mem_range.1 hj
      omega
    · refine lt_of_lt_of_le (nd_sum _ _ (k + P) (by omega) fun i _ => ?_) hS
      exact (natDegree_C_mul_le _ _).trans_lt (natDegree_map_le.trans_lt (hp i))
    · intro x hx
      simp only [eval_finsetSum, eval_monomial, eval_mul, eval_C, eval_map, eval₂_at_apply]
      have h1 : ∑ i, a i * φ (eval x (p i)) = φ x ^ P * ∑ i, a i * φ (U i x) := by
        rw [mul_sum]; refine sum_congr rfl fun i _ => ?_
        rw [hU i x hx, map_mul, map_pow]; ring
      rw [h1, ← hc x hx, mul_sum]
      refine sum_congr rfl fun j _ => by ring
  have := congrArg (fun f => coeff f (P + q)) key
  simpa [finsetSum_coeff, coeff_monomial, hq] using this

/-- descent: a polynomial over R taking values φ (u x) at the points φ x, for more points x of S than its degree, is the image of a K-polynomial -/
theorem descend {K R : Type*} [Field K] [Field R] (φ : K →+* R) (S : Finset K) (f : R[X])
    (u : K → K) (hf : f.natDegree < S.card) (h : ∀ x ∈ S, f.eval (φ x) = φ (u x)) :
    ∃ p : K[X], p.map φ = f ∧ p.natDegree = f.natDegree ∧ ∀ x ∈ S, p.eval x = u x := by
  classical
  let p := Lagrange.interpolate S id u
  have hv : ∀ x ∈ S, p.eval x = u x := fun x hx =>
    Lagrange.eval_interpolate_at_node (v := id) u (Set.injOn_id _) hx
  have hd : p.degree < S.card := Lagrange.degree_interpolate_lt u (Set.injOn_id _)
  have he : p.map φ = f := by
    refine eq_of_degrees_lt_of_eval_index_eq S (v := φ) φ.injective.injOn ?_ ?_ ?_
    · rwa [degree_map]
    · exact degree_le_natDegree.trans_lt (by exact_mod_cast hf)
    · intro x hx; rw [eval_map, eval₂_at_apply, hv x hx, h x hx]
  exact ⟨p, he, by rw [← he, natDegree_map], hv⟩

/-- roots of a nonzero K-polynomial in any finite subset of an extension -/
theorem roots_le {K F : Type*} [Field K] [Field F] [Algebra K F] [DecidableEq F]
    (f : K[X]) (hf : f ≠ 0) (A : Finset F) :
    (A.filter fun r => aeval r f = 0).card ≤ f.natDegree := by
  have h0 : f.map (algebraMap K F) ≠ 0 := Polynomial.map_ne_zero hf
  have := card_le_degree_of_subset_roots (p := f.map (algebraMap K F))
    (Z := A.filter fun r => aeval r f = 0) (by
      intro r hr
      have := (mem_filter.1 hr).2
      rw [mem_roots h0, IsRoot, eval_map_algebraMap]; exact this)
  rwa [natDegree_map] at this

/-- Johnson / Corradi bound -/
theorem johnson {T K : Type*} [DecidableEq T] [DecidableEq K] (L : Finset T) (Dm : Finset K)
    (S : T → Finset K) (A d : ℕ) (hsub : ∀ t ∈ L, S t ⊆ Dm) (hA : ∀ t ∈ L, A ≤ (S t).card)
    (hd : ∀ t ∈ L, ∀ t' ∈ L, t ≠ t' → (S t ∩ S t').card ≤ d) (hdA : d ≤ A) :
    (L.card : ℝ) * ((A : ℝ) ^ 2 - Dm.card * d) ≤ Dm.card * (A - d) := by
  choose! S' hS'1 hS'2 using fun t (ht : t ∈ L) => exists_subset_card_eq (hA t ht)
  let I : T → K → ℝ := fun t x => if x ∈ S' t then 1 else 0
  have hI : ∀ t ∈ L, ∀ t' ∈ L, ∑ x ∈ Dm, I t x * I t' x = (S' t ∩ S' t').card := by
    intro t ht t' _
    have : ∀ x, I t x * I t' x = if x ∈ S' t ∩ S' t' then 1 else 0 := by
      intro x; simp only [I, mem_inter]; split_ifs <;> simp_all
    simp only [this, sum_boole]
    congr 2; ext x; simp only [mem_filter, and_iff_right_iff_imp]
    intro hx; exact hsub t ht (hS'1 t ht (mem_inter.1 hx).1)
  have h1 : ∑ x ∈ Dm, ∑ t ∈ L, I t x = L.card * A := by
    rw [sum_comm]
    have : ∀ t ∈ L, ∑ x ∈ Dm, I t x = A := by
      intro t ht
      have h := hI t ht t ht
      rw [inter_self, hS'2 t ht] at h
      rw [← h]; refine sum_congr rfl fun x _ => ?_
      simp only [I]; split_ifs <;> simp
    rw [sum_congr rfl this]; simp
  have h2 : ∑ x ∈ Dm, (∑ t ∈ L, I t x) ^ 2 ≤ L.card * ((A - d) + L.card * d) := by
    simp only [sq, sum_mul_sum]
    rw [sum_comm]
    have : ∀ t ∈ L, ∑ x ∈ Dm, ∑ t' ∈ L, I t x * I t' x ≤ (A - d) + L.card * d := by
      intro t ht
      rw [sum_comm]
      have : ∀ t' ∈ L, ∑ x ∈ Dm, I t x * I t' x ≤ (if t = t' then (A - d : ℝ) else 0) + d := by
        intro t' ht'
        rw [hI t ht t' ht']
        split_ifs with h
        · subst h; rw [inter_self, hS'2 t ht]; simp
        · have := (card_le_card (inter_subset_inter (hS'1 t ht) (hS'1 t' ht'))).trans (hd t ht t' ht' h)
          simpa using this
      refine (sum_le_sum this).trans ?_
      simp [sum_add_distrib, ht]
    refine (sum_le_sum this).trans ?_
    rw [sum_const, nsmul_eq_mul]
  have h3 := sq_sum_le_card_mul_sum_sq (s := Dm) (f := fun x => ∑ t ∈ L, I t x)
  rw [h1] at h3
  have hn : (0 : ℝ) ≤ Dm.card := by positivity
  have hdA' : (d : ℝ) ≤ A := by exact_mod_cast hdA
  rcases Nat.eq_zero_or_pos L.card with h0 | h0
  · rw [h0]; simp; exact mul_nonneg hn (by linarith)
  · have hL : (0 : ℝ) < L.card := by exact_mod_cast h0
    have h4 := h3.trans (mul_le_mul_of_nonneg_left h2 hn)
    have : (L.card : ℝ) * (L.card * (A:ℝ) ^ 2) ≤ L.card * (Dm.card * ((A - d) + L.card * d)) := by
      nlinarith
    have := le_of_mul_le_mul_left this hL
    nlinarith

/-- one uniform position per stratum (t disjoint strata of size b, n = t b) -/
theorem strata {K : Type*} [DecidableEq K] (t b A : ℕ) (ht : 0 < t) (hb : 0 < b)
    (St : Fin t → Finset K) (hc : ∀ j, (St j).card = b)
    (hdis : ∀ i j, i ≠ j → Disjoint (St i) (St j)) (S : Finset K) (hS : S.card < A) :
    (((Fintype.piFinset St).filter fun x => ∀ j, x j ∈ S).card : ℝ) / (Fintype.piFinset St).card
      ≤ (((A : ℝ) - 1) / (t * b)) ^ t := by
  have e1 : ((Fintype.piFinset St).filter fun x => ∀ j, x j ∈ S)
      = Fintype.piFinset fun j => St j ∩ S := by
    ext x; simp [forall_and]
  rw [e1, Fintype.card_piFinset, Fintype.card_piFinset]
  simp only [hc, prod_const, card_univ, Fintype.card_fin]
  have hsum : ∑ j, (St j ∩ S).card ≤ S.card := by
    rw [← card_biUnion]
    · exact card_le_card (by intro x hx; obtain ⟨j, _, hj⟩ := mem_biUnion.1 hx; exact (mem_inter.1 hj).2)
    · intro i _ j _ hij
      exact (hdis i j hij).mono inter_subset_left inter_subset_left
  have hsum' : ∑ j, ((St j ∩ S).card : ℝ) ≤ A - 1 := by
    have : ∑ j, (St j ∩ S).card + 1 ≤ A := by omega
    have : ((∑ j, (St j ∩ S).card + 1 : ℕ) : ℝ) ≤ A := by exact_mod_cast this
    push_cast at this; linarith
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have am := Real.geom_mean_le_arith_mean_weighted (univ : Finset (Fin t)) (fun _ => (t : ℝ)⁻¹)
    (fun j => ((St j ∩ S).card : ℝ)) (by intros; positivity) (by simp [ht'.ne']) (by intros; positivity)
  rw [Real.finsetProd_rpow _ _ (by intros; positivity), ← mul_sum] at am
  have hP : (0 : ℝ) ≤ ∏ j, ((St j ∩ S).card : ℝ) := by positivity
  have am2 := pow_le_pow_left₀ (Real.rpow_nonneg hP _) am t
  rw [Real.rpow_inv_natCast_pow hP ht.ne'] at am2
  have am3 : ((t : ℝ)⁻¹ * ∑ j, ((St j ∩ S).card : ℝ)) ^ t ≤ ((t : ℝ)⁻¹ * (A - 1)) ^ t := by
    gcongr
  push_cast
  rw [div_le_iff₀ (by positivity), ← mul_pow]
  have : ((A : ℝ) - 1) / (t * b) * b = (t : ℝ)⁻¹ * (A - 1) := by field_simp
  rw [this]; exact am2.trans am3

/-- two non-conjugate degree-c points fix J of degree < 2c from Z' J -/
theorem two_point_unique {K F : Type*} [Field K] [Field F] [Algebra K F] [FiniteDimensional K F]
    (c : ℕ) (r r' : F) (hr : (minpoly K r).natDegree = c) (hr' : (minpoly K r').natDegree = c)
    (hne : minpoly K r ≠ minpoly K r') (Z' J J' : K[X]) (hZ : aeval r Z' ≠ 0) (hZ' : aeval r' Z' ≠ 0)
    (hJ : J.degree < (2 * c : ℕ)) (hJ' : J'.degree < (2 * c : ℕ))
    (h1 : aeval r (Z' * J) = aeval r (Z' * J')) (h2 : aeval r' (Z' * J) = aeval r' (Z' * J')) :
    J = J' := by
  have i1 : IsIntegral K r := Algebra.IsIntegral.isIntegral r
  have i2 : IsIntegral K r' := Algebra.IsIntegral.isIntegral r'
  rw [map_mul, map_mul] at h1 h2
  have d1 : minpoly K r ∣ J - J' := minpoly.dvd K r (by rw [map_sub, mul_left_cancel₀ hZ h1, sub_self])
  have d2 : minpoly K r' ∣ J - J' := minpoly.dvd K r' (by rw [map_sub, mul_left_cancel₀ hZ' h2, sub_self])
  have hco : IsCoprime (minpoly K r) (minpoly K r') := by
    rw [(minpoly.irreducible i1).coprime_iff_not_dvd]
    intro h
    exact hne (eq_of_monic_of_associated (minpoly.monic i1) (minpoly.monic i2)
      ((minpoly.irreducible i1).associated_of_dvd (minpoly.irreducible i2) h))
  have d := hco.mul_dvd d1 d2
  rw [← sub_eq_zero]
  refine eq_zero_of_dvd_of_degree_lt d ?_
  rw [degree_mul, degree_eq_natDegree (minpoly.ne_zero i1), degree_eq_natDegree (minpoly.ne_zero i2), hr, hr']
  refine (degree_sub_le _ _).trans_lt ?_
  have : ((2 * c : ℕ) : WithBot ℕ) = c + c := by rw [two_mul]; simp
  rw [← this]; exact max_lt hJ hJ'

end BinaryTwoChallenge
#print axioms BinaryTwoChallenge.batched_iff
#print axioms BinaryTwoChallenge.batched_deg
#print axioms BinaryTwoChallenge.coef
#print axioms BinaryTwoChallenge.descend
#print axioms BinaryTwoChallenge.roots_le
#print axioms BinaryTwoChallenge.johnson
#print axioms BinaryTwoChallenge.strata
#print axioms BinaryTwoChallenge.two_point_unique
