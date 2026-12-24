import Mathlib
/-! Subspace polynomials over a Cantor basis, sums over a subspace, and the algebra of the layer and Laurent steps. -/
set_option linter.deprecated false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
open Finset Polynomial Lagrange
namespace SealLayers
variable {K : Type*} [Field K] [DecidableEq K]

lemma roots_le (G : K[X]) (hG : G ≠ 0) (S : Finset K) (h : ∀ z ∈ S, G.eval z = 0) :
    #S ≤ G.natDegree :=
  card_le_degree_of_subset_roots fun z hz => (mem_roots hG).2 (h z hz)

lemma agree_le {G H : K[X]} (hG : G ≠ H) {d} (h1 : G.natDegree ≤ d) (h2 : H.natDegree ≤ d)
    (S : Finset K) (h : ∀ z ∈ S, G.eval z = H.eval z) : #S ≤ d :=
  (roots_le (G - H) (sub_ne_zero.2 hG) S fun z hz => by simp [h z hz]).trans
    ((natDegree_sub_le _ _).trans (max_le h1 h2))

/-- sparse polynomial with distinct exponents ≤ d: a nonzero coefficient gives ≤ d roots. -/
lemma sparse {ι : Type*} [Fintype ι] (ex : ι → ℕ) (hi : Function.Injective ex) {d} (hd : ∀ i, ex i ≤ d)
    (e : ι → K) (he : e ≠ 0) (S : Finset K) (h : ∀ τ ∈ S, ∑ i, τ ^ ex i * e i = 0) : #S ≤ d := by
  classical
  set p : K[X] := ∑ i, monomial (ex i) (e i) with hp
  have hne : p ≠ 0 := by
    intro h0; apply he; funext i
    have := congrArg (coeff · (ex i)) h0
    simpa [hp, coeff_monomial, hi.eq_iff] using this
  refine (roots_le p hne S fun τ hτ => ?_).trans
    (natDegree_sum_le_of_forall_le _ _ fun i _ => (natDegree_monomial_le _).trans (hd i))
  simpa [hp, eval_finset_sum, mul_comm] using h τ hτ

/-- Batching by powers of one challenge: two different vectors of length n+1 give equal sums for at most n challenges (in a layer, n = 7 for γ and n = 24 for α). -/
theorem batch {n : ℕ} (y y' : Fin (n+1) → K) (hy : y ≠ y') (S : Finset K)
    (h : ∀ g ∈ S, ∑ j : Fin (n+1), g ^ (j:ℕ) * y j = ∑ j : Fin (n+1), g ^ (j:ℕ) * y' j) : #S ≤ n :=
  sparse Fin.val Fin.val_injective (fun i => by omega) (y - y') (sub_ne_zero.2 hy) S fun g hg => by
    simp [mul_sub, sum_sub_distrib, h g hg]

/-! ### Subspace polynomials (any k in place of 7) -/
section SubspacePolys
/-- s_0 = x, s_(k+1) = s_k^2 + s_k -/
def sf {R : Type*} [CommRing R] : ℕ → R → R
  | 0, x => x
  | k+1, x => sf k x ^ 2 + sf k x

lemma sf_succ' {R : Type*} [CommRing R] (k) (x : R) : sf (k+1) x = sf k (x ^ 2 + x) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [sf, ih, sf]

lemma eval_sf (k) (x : K) : (sf k (X : K[X])).eval x = sf k x := by
  induction k with
  | zero => simp [sf]
  | succ k ih => simp [sf, ih]

lemma sf_monic (k) : (sf k (X : K[X])).Monic ∧ (sf k (X : K[X])).natDegree = 2 ^ k := by
  induction k with
  | zero => simp [sf, monic_X]
  | succ k ih =>
    have h1 : (sf k (X : K[X]) ^ 2).natDegree = 2 ^ (k+1) := by rw [natDegree_pow, ih.2]; ring
    have h2 : (sf k (X : K[X])).natDegree < (sf k (X : K[X]) ^ 2).natDegree := by
      rw [h1, ih.2]; exact Nat.pow_lt_pow_right (by norm_num) (by omega)
    exact ⟨(ih.1.pow 2).add_of_left (degree_lt_degree h2), by rw [sf, natDegree_add_eq_left_of_natDegree_lt h2, h1]⟩

lemma sf_zero_of_le {k j} {x : K} (h : sf k x = 0) (hj : k ≤ j) : sf j x = 0 := by
  induction j, hj using Nat.le_induction with
  | base => exact h
  | succ j _ ih => simp [sf, ih]

theorem sf7 {R : Type*} [CommRing R] [CharP R 2] (x : R) : sf 7 x = ∑ i ∈ range 8, x ^ 2 ^ i := by
  have h2 : (2:R) = 0 := CharTwo.two_eq_zero
  have s3 : ∀ x : R, sf 2 x = x ^ 4 + x := fun x => by
    simp only [sf, CharTwo.add_sq]; linear_combination x ^ 2 * h2
  have e3 : sf 3 x = x^8 + x^4 + x^2 + x := by rw [sf, s3]; simp only [CharTwo.add_sq]; ring
  have e4 : sf 4 x = x^16 + x := by
    rw [sf, e3]; simp only [CharTwo.add_sq]; linear_combination (x^8+x^4+x^2) * h2
  have e5 : sf 5 x = x^32 + x^16 + x^2 + x := by rw [sf, e4]; simp only [CharTwo.add_sq]; ring
  have e6 : sf 6 x = x^64 + x^16 + x^4 + x := by
    rw [sf, e5]; simp only [CharTwo.add_sq]; linear_combination (x^32+x^2) * h2
  rw [sf, e6]; simp only [CharTwo.add_sq, sum_range_succ]; ring

variable [CharP K 2]
lemma sf_add (k) (x y : K) : sf k (x + y) = sf k x + sf k y := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [sf, ih, CharTwo.add_sq]; ring

theorem sf_deriv (k) : derivative (sf k (X : K[X])) = 1 := by
  induction k with
  | zero => simp [sf]
  | succ k ih => simp [sf, ih, derivative_pow, CharTwo.two_eq_zero]

/-- Cantor basis b_0..b_(n-1). -/
structure Cantor (n : ℕ) (b : ℕ → K) : Prop where
  zero : b 0 = 1
  step : ∀ i, i + 1 < n → b (i+1) ^ 2 + b (i+1) = b i

lemma sf_b {n b} (h : Cantor (K := K) n b) : ∀ k < n, sf k (b k) = 1 := by
  intro k hk
  induction k with
  | zero => exact h.zero
  | succ k ih => rw [sf_succ', h.step k hk, ih (by omega)]

/-- D_k = all subset sums of b_0..b_(k-1) -/
def Dom (b : ℕ → K) (k : ℕ) : Finset K := (powerset (range k)).image fun d => ∑ i ∈ d, b i

lemma Dom_succ (b : ℕ → K) (k) : Dom b (k+1) = Dom b k ∪ (Dom b k).image (b k + ·) := by
  rw [Dom, range_add_one, powerset_insert, image_union, Dom, image_image, image_image]
  congr 1
  apply image_congr; intro d hd
  have : k ∉ d := fun h => by simpa using (mem_powerset.1 (mem_coe.1 hd)) h
  simp [sum_insert this]

lemma Dom_spec {n b} (h : Cantor (K := K) n b) : ∀ k ≤ n, (∀ w ∈ Dom b k, sf k w = 0) ∧ #(Dom b k) = 2 ^ k := by
  intro k hk
  induction k with
  | zero => simp [Dom, sf]
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih (by omega)
    have h3 : ∀ w ∈ (Dom b k).image (b k + ·), sf k w = 1 := by
      intro w hw; obtain ⟨v, hv, rfl⟩ := mem_image.1 hw
      rw [sf_add, h1 v hv, sf_b h k hk, add_zero]
    rw [Dom_succ]
    constructor
    · intro w hw
      rcases mem_union.1 hw with hw | hw
      · simp [sf, h1 w hw]
      · simp [sf, h3 w hw, CharTwo.add_self_eq_zero]
    · rw [card_union_of_disjoint, card_image_of_injective _ (add_right_injective _), h2]; · ring
      rw [disjoint_left]; intro w a c
      exact zero_ne_one ((h1 w a).symm.trans (h3 w c))

/-- s is the vanishing polynomial of D. -/
theorem sf_nodal {k b} (h : Cantor (K := K) k b) : sf k (X : K[X]) = nodal (Dom b k) id := by
  obtain ⟨h1, h2⟩ := Dom_spec h k le_rfl
  have m := sf_monic (K := K) k
  apply eq_of_degree_sub_lt_of_eval_finset_eq (Dom b k)
  · have e : (sf k (X : K[X])).degree = #(Dom b k) := by rw [degree_eq_natDegree m.1.ne_zero, m.2, h2]
    rw [← e]
    exact degree_sub_lt (by rw [e, degree_nodal]) m.1.ne_zero (by rw [m.1, nodal_monic])
  · intro w hw
    rw [eval_sf, h1 w hw]; exact (eval_nodal_at_node (v := id) hw).symm

theorem ker_sf {k b} (h : Cantor (K := K) k b) (x : K) : sf k x = 0 ↔ x ∈ Dom b k := by
  rw [← eval_sf, sf_nodal h, eval_nodal, prod_eq_zero_iff]; simp [sub_eq_zero]

lemma weight_one {k b} (h : Cantor (K := K) k b) {w} (hw : w ∈ Dom b k) : nodalWeight (Dom b k) id w = 1 := by
  rw [nodalWeight_eq_eval_derivative_nodal hw, ← sf_nodal h, sf_deriv]; simp

/-- the Lagrange basis of D is L_d = s/(Z + w_d), and sums to 1. -/
theorem basis_mul {k b} (h : Cantor (K := K) k b) {w} (hw : w ∈ Dom b k) :
    Lagrange.basis (Dom b k) id w * (X + C w) = sf k X ∧ ∑ w ∈ Dom b k, Lagrange.basis (Dom b k) id w = 1 := by
  refine ⟨?_, sum_basis (Set.injOn_id _) ⟨w, hw⟩⟩
  rw [basis_eq_prod_sub_inv_mul_nodal_div hw, weight_one h hw, sf_nodal h, ← CharTwo.sub_eq_add,
    ← nodal_erase_eq_nodal_div hw, nodal_eq_mul_nodal_erase hw]
  simp [mul_comm]

lemma sum_coeff {k b} (h : Cantor (K := K) k b) (P : K[X]) (hP : P.natDegree < 2 ^ k) :
    ∑ w ∈ Dom b k, P.eval w = P.coeff (2 ^ k - 1) := by
  have h2 := (Dom_spec h k le_rfl).2
  rw [← h2] at hP ⊢
  rw [coeff_eq_sum (v := id) (Set.injOn_id _) (degree_le_natDegree.trans_lt (by exact_mod_cast hP))]
  apply sum_congr rfl; intro w hw
  have := weight_one h hw
  rw [nodalWeight, prod_inv_distrib, inv_eq_one] at this
  rw [this]; simp

/-- X_p, p given by its set of binary digits. -/
noncomputable def Xp (p : Finset ℕ) : K[X] := ∏ i ∈ p, sf i X

lemma Xp_spec (p) : (Xp p : K[X]).Monic ∧ (Xp p : K[X]).natDegree = ∑ i ∈ p, 2 ^ i :=
  ⟨monic_prod_of_monic _ _ fun i _ => (sf_monic i).1, by
    rw [Xp, natDegree_prod_of_monic _ _ fun i _ => (sf_monic i).1]; simp [(sf_monic _).2]⟩

/-- sum over D of X_p is [p = 2^k - 1], for EVERY p. -/
theorem sum_Xp {k b} (h : Cantor (K := K) k b) (p : Finset ℕ) :
    ∑ w ∈ Dom b k, (Xp p).eval w = if p = range k then 1 else 0 := by
  have g : ∑ i ∈ range k, 2 ^ i = 2 ^ k - 1 := by rw [Nat.geomSum_eq (le_refl 2)]; simp
  have hp : 0 < 2 ^ k := by positivity
  by_cases hs : p ⊆ range k
  · have := sum_le_sum_of_subset (f := fun i => 2 ^ i) hs
    rw [sum_coeff h _ (by rw [(Xp_spec p).2]; omega)]
    split_ifs with e
    · rw [← g, ← e, ← (Xp_spec (K := K) p).2]; exact (Xp_spec p).1
    · apply coeff_eq_zero_of_natDegree_lt
      rw [(Xp_spec p).2, ← g]
      obtain ⟨i, hi, hn⟩ := exists_of_ssubset (Finset.ssubset_iff_subset_ne.2 ⟨hs, e⟩)
      exact sum_lt_sum_of_subset hs hi hn (by positivity) (fun _ _ _ => by positivity)
  · rw [if_neg (fun e : p = range k => hs (e ▸ Subset.rfl))]
    obtain ⟨i, hi, hn⟩ := not_subset.1 hs
    refine sum_eq_zero fun w hw => ?_
    rw [Xp, eval_prod]
    exact prod_eq_zero hi (by rw [eval_sf]; exact sf_zero_of_le ((ker_sf h w).2 hw) (by simpa using hn))

/-- **Sum over D.** H sent in the basis X_p, p ≤ d, with h_(2^k-1) forced to a value other than
the sum over D of the true H*: ≤ d coins (k = 7, d = 381). -/
theorem domain_sum_coins {k b} (h : Cantor (K := K) k b) {d} (Ps : Finset (Finset ℕ)) (hk : range k ∈ Ps)
    (hd : ∀ p ∈ Ps, ∑ i ∈ p, 2 ^ i ≤ d) (c : Finset ℕ → K) (H : K[X]) (hH : H.natDegree ≤ d)
    (hne : c (range k) ≠ ∑ w ∈ Dom b k, H.eval w) (S : Finset K)
    (hS : ∀ z ∈ S, ∑ p ∈ Ps, c p * (Xp p).eval z = H.eval z) : #S ≤ d := by
  refine agree_le (G := ∑ p ∈ Ps, C (c p) * Xp p) ?_ ?_ hH S (by simpa [eval_finset_sum] using hS)
  · rintro rfl; apply hne
    simp only [eval_finset_sum, eval_mul, eval_C]
    rw [sum_comm]; simp [← mul_sum, sum_Xp h, hk]
  · exact natDegree_sum_le_of_forall_le _ _ fun p hp =>
      (natDegree_C_mul_le _ _).trans ((Xp_spec p).2.le.trans (hd p hp))

/-- true side of the sum over D: H* = sum_j g_j om_j M_j, om_j interpolating o_j on D: degree and D-sum. -/
theorem domain_sum_true {J : Type*} [Fintype J] {b} (h : Cantor (K := K) 7 b) (g : J → K) (o : J → K → K)
    (M : J → K[X]) (hM : ∀ j, (M j).natDegree ≤ 254) :
    let H := ∑ j, C (g j) * (interpolate (Dom b 7) id (o j) * M j)
    H.natDegree ≤ 381 ∧ ∑ w ∈ Dom b 7, H.eval w = ∑ j, g j * ∑ w ∈ Dom b 7, o j w * (M j).eval w := by
  constructor
  · refine natDegree_sum_le_of_forall_le _ _ fun j _ => (natDegree_C_mul_le _ _).trans
      (natDegree_mul_le.trans (add_le_add (b := 127) ?_ (hM j)))
    have := degree_interpolate_le (s := Dom b 7) (v := id) (o j) (Set.injOn_id _)
    rw [(Dom_spec h 7 le_rfl).2] at this
    exact natDegree_le_of_degree_le this
  · simp only [eval_finset_sum, eval_mul, eval_C, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => sum_congr rfl fun w hw => ?_
    have := eval_interpolate_at_node (v := id) (o j) (Set.injOn_id _) hw
    simp only [id] at this; rw [this]

end SubspacePolys

variable [CharP K 2]
/-! ### Laurent products and the two-sided claim -/
section LaurentProducts
variable {P : Type*} [Fintype P] {n : ℕ}
/-- T^n h(T) -/
noncomputable def lau (U S : P → Fin (n+1) → K) : K[X] :=
  ∑ p, ∑ β : Fin (n+1), ∑ γ : Fin (n+1), monomial (n - β + γ) (U p β * S p γ)

theorem lau_coeff (U S : P → Fin (n+1) → K) :
    (lau U S).coeff n = ∑ p, ∑ β, U p β * S p β ∧ (lau U S).natDegree ≤ 2 * n ∧ ∀ t : K, t ≠ 0 →
    (lau U S).eval t = t ^ n * ∑ p, (∑ β : Fin (n+1), U p β * t⁻¹ ^ (β:ℕ)) * ∑ γ : Fin (n+1), t ^ (γ:ℕ) * S p γ := by
  refine ⟨?_, ?_, fun t ht => ?_⟩
  · have : ∀ β γ : Fin (n+1), (n - β + γ = n) ↔ β = γ := fun β γ => by rw [Fin.ext_iff]; omega
    simp [lau, coeff_monomial, this]
  · exact natDegree_sum_le_of_forall_le _ _ fun _ _ => natDegree_sum_le_of_forall_le _ _ fun β _ =>
      natDegree_sum_le_of_forall_le _ _ fun γ _ => (natDegree_monomial_le _).trans (by omega)
  · simp only [lau, eval_finset_sum, eval_monomial, sum_mul_sum]
    simp only [mul_sum]
    refine sum_congr rfl fun _ _ => sum_congr rfl fun β _ => sum_congr rfl fun γ _ => ?_
    rw [pow_add, pow_sub₀ _ ht (by omega), inv_pow]; ring

/-- two-sided claim: h_k, -n ≤ k ≤ n, with h_0 false: the outgoing claim is true at ≤ 2n coins (n = 127). -/
theorem two_sided_claim (U S : P → Fin (n+1) → K) (h : ℤ → K) (h0 : h 0 ≠ ∑ p, ∑ β, U p β * S p β) (T : Finset K)
    (hT : ∀ t ∈ T, t ≠ 0 ∧ ∑ i ∈ range (2*n+1), h ((i:ℤ) - n) * t ^ ((i:ℤ) - n) =
      ∑ p, (∑ β : Fin (n+1), U p β * t⁻¹ ^ (β:ℕ)) * ∑ γ : Fin (n+1), t ^ (γ:ℕ) * S p γ) : #T ≤ 2 * n := by
  obtain ⟨a, b, c⟩ := lau_coeff U S
  refine agree_le (G := ∑ i ∈ range (2*n+1), monomial i (h ((i:ℤ) - n))) ?_ ?_ b T fun t ht => ?_
  · intro e; apply h0
    rw [← a, ← e]; simp [coeff_monomial]; omega
  · exact natDegree_sum_le_of_forall_le _ _ fun i hi => (natDegree_monomial_le _).trans
      (by have := mem_range.1 hi; omega)
  · rw [c t (hT t ht).1, ← (hT t ht).2]
    simp only [eval_finset_sum, eval_monomial, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    have := (hT t ht).1
    rw [zpow_sub₀ this, zpow_natCast, zpow_natCast]; field_simp
end LaurentProducts

/-! ### Conjugate nodes and the Frobenius sum -/
def Bit (x : K) : Prop := x = 0 ∨ x = 1
lemma Bit.pow {x : K} (h : Bit x) (j : ℕ) : x ^ 2 ^ j = x := by rcases h with rfl | rfl <;> simp
lemma fsum {ι} (s : Finset ι) (f : ι → K) (j : ℕ) : (∑ i ∈ s, f i) ^ 2 ^ j = ∑ i ∈ s, f i ^ 2 ^ j :=
  sum_pow_char_pow 2 j s f
lemma finj (j : ℕ) {x y : K} (h : x ^ 2 ^ j = y ^ 2 ^ j) : x = y := (iterateFrobenius K 2 j).injective h

/-- identity: sum_j y*_j^(2^(7-j)) = v*^128. -/
theorem frobenius_chain_identity {I D E : Type*} [Fintype I] [Fintype D] [Fintype E] (τ θ : I → K) (ω : D → K) (W : E → K)
    (P : D → E → K) (q : I → D → E → K) (hq : ∀ i d e, Bit (q i d e))
    (htr : ∀ i d e, ∑ j ∈ range 8, (θ i * P d e) ^ 2 ^ j = q i d e) :
    ∑ j ∈ range 8, ((∑ i, τ i ^ 2 ^ j * θ i) * ∑ d, ω d ^ 2 ^ j * ∑ e, W e ^ 2 ^ j * P d e) ^ 2 ^ (7 - j)
      = (∑ i, ∑ d, ∑ e, τ i * ω d * W e * q i d e) ^ 2 ^ 7 := by
  have : ∀ j ∈ range 8, ((∑ i, τ i ^ 2 ^ j * θ i) * ∑ d, ω d ^ 2 ^ j * ∑ e, W e ^ 2 ^ j * P d e) ^ 2 ^ (7 - j)
      = ∑ i, ∑ d, ∑ e, (τ i * ω d * W e) ^ 2 ^ 7 * (θ i * P d e) ^ 2 ^ (8 - 1 - j) := by
    intro j hj
    have e7 : 2 ^ 7 = 2 ^ j * 2 ^ (7 - j) := by rw [← pow_add]; congr 1; have := mem_range.1 hj; omega
    rw [e7]
    simp only [sum_mul]
    simp only [mul_sum, fsum, pow_mul, ← mul_pow]
    refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
    congr 1; simp only [mul_pow]; ring
  rw [sum_congr rfl this, fsum, sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [fsum, sum_comm]
  refine sum_congr rfl fun d _ => ?_
  rw [fsum, sum_comm]
  refine sum_congr rfl fun e _ => ?_
  rw [← mul_sum, sum_range_reflect (fun j => (θ i * P d e) ^ 2 ^ j), htr, mul_pow _ (q i d e), (hq i d e).pow]

/-- v false, y_7 forced: 7 roots. -/
theorem frob_top_roots (v v' : K) (hv : v ≠ v') (y y' : ℕ → K)
    (h' : ∑ j ∈ range 8, y' j ^ 2 ^ (7 - j) = v' ^ 2 ^ 7)
    (h7 : y 7 = v ^ 2 ^ 7 + ∑ j ∈ range 7, y j ^ 2 ^ (7 - j)) (S : Finset K)
    (hS : ∀ g ∈ S, ∑ j : Fin 8, g ^ (j:ℕ) * y j = ∑ j : Fin 8, g ^ (j:ℕ) * y' j) : #S ≤ 7 := by
  refine batch (n := 7) (fun j => y j) (fun j => y' j) (fun e => hv (finj 7 ?_)) S hS
  have : ∀ j ∈ range 8, y' j ^ 2 ^ (7 - j) = y j ^ 2 ^ (7 - j) := fun j hj => by
    rw [show y j = y' j from congrFun e ⟨j, mem_range.1 hj⟩]
  rw [← h', sum_congr rfl this, sum_range_succ, Nat.sub_self, pow_zero, pow_one, h7, add_left_comm,
    CharTwo.add_self_eq_zero, add_zero]

/-- m1 forced, or q0 forced: 3 roots. -/
theorem fold_forced_roots (v m0 m2 m3 : K) (M : K[X]) (hM : M.natDegree ≤ 3) (hv : v ≠ M.eval 0 + M.eval 1) (S : Finset K)
    (hS : ∀ ρ ∈ S, m0 + (v + m2 + m3) * ρ + m2 * ρ^2 + m3 * ρ^3 = M.eval ρ) : #S ≤ 3 := by
  refine agree_le (G := C m0 + C (v + m2 + m3) * X + C m2 * X^2 + C m3 * X^3) ?_ (by compute_degree) hM S
    (fun ρ h => by simpa using hS ρ h)
  rintro rfl; apply hv; simp
  linear_combination (-(m0 + m2 + m3)) * (CharTwo.two_eq_zero (R := K))

/-- <u, L S> = <L^T u, S>; on constant bits the mask moves the constants into h_0 and the
committed values there are free. -/
theorem mask_transpose {A B : Type*} [Fintype A] [Fintype B] [DecidableEq B] (L : A → B → K) (u : A → K)
    (Cs : Finset B) (cst W : B → K) :
    ∑ a, u a * (∑ x, L a x * if x ∈ Cs then cst x else W x) + ∑ x ∈ Cs, (∑ a, L a x * u a) * cst x
      = ∑ x, (if x ∈ Cs then 0 else ∑ a, L a x * u a) * W x := by
  have : ∑ x ∈ Cs, (∑ a, L a x * u a) * cst x = ∑ x, if x ∈ Cs then (∑ a, L a x * u a) * cst x else 0 := by
    simp
  simp only [mul_sum]
  rw [this, sum_comm, ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  have e : ∀ y, ∑ a, u a * (L a x * y) = (∑ a, L a x * u a) * y := fun y => by
    rw [sum_mul]; exact sum_congr rfl fun _ _ => by ring
  rw [e]; split_ifs <;> simp [CharTwo.add_self_eq_zero]

lemma sf_comp {R : Type*} [CommRing R] (a b : ℕ) (x : R) : sf (a + b) x = sf a (sf b x) := by
  induction a with
  | zero => simp [sf]
  | succ a ih => rw [Nat.add_right_comm, sf, ih, sf]

lemma sf_two_pow (k : ℕ) : ∀ x : K, sf (2 ^ k) x = x ^ 2 ^ 2 ^ k + x := by
  induction k with
  | zero => intro x; simp [sf]
  | succ k ih =>
    intro x
    rw [pow_succ, mul_two, sf_comp, ih, ih, add_pow_char_pow, ← pow_mul, ← pow_add]
    linear_combination x ^ 2 ^ 2 ^ k * (CharTwo.two_eq_zero (R := K))

open Classical in
/-- GF(2^128) has a Cantor basis of length 128, so the theorems on layers apply to the field of the page. -/
theorem cantor_exists : ∃ b : ℕ → GaloisField 2 128, Cantor 128 b := by
  letI := Fintype.ofFinite (GaloisField 2 128)
  have hc : Fintype.card (GaloisField 2 128) = 2 ^ 128 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 128 (by norm_num)]
  obtain ⟨w, hw⟩ : ∃ w : GaloisField 2 128, sf 127 w ≠ 0 := by
    by_contra h
    have := roots_le (sf 127 (X : (GaloisField 2 128)[X])) (sf_monic 127).1.ne_zero univ
      fun z _ => by rw [eval_sf]; exact not_not.1 fun e => h ⟨z, e⟩
    rw [card_univ, hc, (sf_monic 127).2] at this
    exact absurd this (by norm_num)
  have h0 : sf 127 w ^ 2 + sf 127 w = 0 := by
    have := sf_two_pow 7 w
    rw [show 2 ^ 2 ^ 7 = Fintype.card (GaloisField 2 128) by rw [hc]; norm_num, FiniteField.pow_card,
      CharTwo.add_self_eq_zero] at this
    exact this
  refine ⟨fun i => sf (127 - i) w, ?_, fun i hi => ?_⟩
  · exact mul_left_cancel₀ hw (by rw [mul_one, ← sq]; exact CharTwo.add_eq_zero.1 h0)
  · rw [show 127 - i = 127 - (i + 1) + 1 by omega, sf]

open Classical in
/-- In GF(2^128) the domain of a layer is the set of 128 bytes of trace zero, and some byte has trace one. -/
theorem layer_instance : ∃ b : ℕ → GaloisField 2 128, Cantor 7 b ∧ #(Dom b 7) = 128 ∧
    (∀ x, x ∈ Dom b 7 ↔ ∑ i ∈ range 8, x ^ 2 ^ i = 0) ∧ ∑ i ∈ range 8, b 7 ^ 2 ^ i = 1 := by
  obtain ⟨b, h⟩ := cantor_exists
  have h7 : Cantor 7 b := ⟨h.zero, fun i hi => h.step i (by omega)⟩
  exact ⟨b, h7, (Dom_spec h7 7 le_rfl).2, fun x => by rw [← ker_sf h7, sf7], by rw [← sf7, sf_b h 7 (by norm_num)]⟩

/-- fold of a table along one Boolean variable -/
def fold {Z : Type*} (T : Bool → Z → K) (ρ : K) (x : Z) : K := (1 + ρ) * T false x + ρ * T true x

lemma eval_aeval {ι : Type*} (f : ι → K[X]) (R : MvPolynomial ι K) (a : K) :
    (MvPolynomial.aeval f R).eval a = MvPolynomial.eval (fun i => (f i).eval a) R := by
  induction R using MvPolynomial.induction_on <;> simp [*]

/-- **One fold round, composed.** Claim sum Om Q(A) over (bit, rest), Q quadratic and lane-wise.
A false v becomes the true claim on the folded tables at ≤ 3 coins. -/
theorem fold_round {Z L ι : Type*} [Fintype Z] [Fintype L] (Q : L → MvPolynomial ι K)
    (hQ : ∀ l, (Q l).totalDegree ≤ 2) (Om : L → Bool → Z → K) (A : ι → Bool → Z → K) (v m0 m2 m3 : K)
    (hv : v ≠ ∑ s, ∑ x, ∑ l, Om l s x * MvPolynomial.eval (fun y => A y s x) (Q l)) (S : Finset K)
    (hS : ∀ ρ ∈ S, m0 + (v + m2 + m3) * ρ + m2 * ρ^2 + m3 * ρ^3
      = ∑ x, ∑ l, fold (Om l) ρ x * MvPolynomial.eval (fun y => fold (A y) ρ x) (Q l)) : #S ≤ 3 := by
  let ln : (Bool → Z → K) → Z → K[X] := fun T x => (1 + X) * C (T false x) + X * C (T true x)
  have d : ∀ T x, (ln T x).natDegree ≤ 1 := fun T x => by simp only [ln]; compute_degree
  have e : ∀ T x ρ, (ln T x).eval ρ = fold T ρ x := fun T x ρ => by
    simp only [ln, fold, eval_add, eval_mul, eval_C, eval_X, eval_one]
  refine fold_forced_roots v m0 m2 m3 (∑ x, ∑ l, ln (Om l) x * MvPolynomial.aeval (fun y => ln (A y) x) (Q l)) ?_ ?_ S ?_
  · exact natDegree_sum_le_of_forall_le _ _ fun x _ => natDegree_sum_le_of_forall_le _ _ fun l _ =>
      natDegree_mul_le.trans (add_le_add (d _ _) (MvPolynomial.aeval_natDegree_le _ (hQ l) _ fun y => d _ _))
  · simp only [eval_finset_sum, eval_mul, eval_aeval, e]
    simpa [fold, CharTwo.add_self_eq_zero, add_comm] using hv
  · simpa only [eval_finset_sum, eval_mul, eval_aeval, e] using hS

/-- folding Om = sum g_j W^(2^j), W a tensor in the bound bit, multiplies g_j by one factor. -/
theorem fold_Om {Z : Type*} (g : ℕ → K) (f : Bool → K) (W : Z → K) (ρ : K) (x : Z) :
    fold (fun s x => ∑ j ∈ range 8, g j * (f s * W x) ^ 2 ^ j) ρ x
      = ∑ j ∈ range 8, (g j * ((1 + ρ) * f false ^ 2 ^ j + ρ * f true ^ 2 ^ j)) * W x ^ 2 ^ j := by
  simp only [fold, mul_sum, ← sum_add_distrib, mul_pow]
  exact sum_congr rfl fun _ _ => by ring

/-- **The first two layer steps composed.** P_e of degree ≤ 254 with Tr(th_i P_e(w)) the gate bit on D.
A false incoming claim gives, off 7 coins gam and then off 381 coins z, H(z) ≠ sum_e Om_e P_e(z). -/
theorem layer_sum_coins [Fintype K] {I E : Type*} [Fintype I] [Fintype E] {b} (h : Cantor (K := K) 7 b)
    (τ θ : I → K) (ω : K → K) (W : E → K) (P : E → K[X]) (hP : ∀ e, (P e).natDegree ≤ 254)
    (q : I → K → E → K) (hq : ∀ i w e, Bit (q i w e))
    (htr : ∀ i, ∀ w ∈ Dom b 7, ∀ e, ∑ j ∈ range 8, (θ i * (P e).eval w) ^ 2 ^ j = q i w e)
    (v : K) (hv : v ≠ ∑ i, ∑ w ∈ Dom b 7, ∑ e, τ i * ω w * W e * q i w e)
    (y : ℕ → K) (h7 : y 7 = v ^ 2 ^ 7 + ∑ j ∈ range 7, y j ^ 2 ^ (7 - j))
    (Ps : Finset (Finset ℕ)) (hk : range 7 ∈ Ps) (hd : ∀ p ∈ Ps, ∑ i ∈ p, 2 ^ i ≤ 381) :
    ∃ Bad : Finset K, #Bad ≤ 7 ∧ ∀ γ ∉ Bad, ∀ c : Finset ℕ → K, c (range 7) = ∑ j : Fin 8, γ ^ (j:ℕ) * y j →
      #{z : K | ∑ p ∈ Ps, c p * (Xp p).eval z = ∑ e, (∑ j : Fin 8, (γ ^ (j:ℕ) * (∑ i, τ i ^ 2 ^ (j:ℕ) * θ i) *
        (interpolate (Dom b 7) id fun w => ω w ^ 2 ^ (j:ℕ)).eval z) * W e ^ 2 ^ (j:ℕ)) * (P e).eval z} ≤ 381 := by
  let y' : ℕ → K := fun j => (∑ i, τ i ^ 2 ^ j * θ i) * ∑ w ∈ Dom b 7, ω w ^ 2 ^ j * ∑ e, W e ^ 2 ^ j * (P e).eval w
  have id1 := frobenius_chain_identity (D := Dom b 7) τ θ (fun w => ω w) W (fun w e => (P e).eval w.1) (fun i w e => q i w e)
    (fun _ _ _ => hq _ _ _) (fun i w e => htr i w w.2 e)
  have id1 : ∑ j ∈ range 8, y' j ^ 2 ^ (7 - j) = (∑ i, ∑ w ∈ Dom b 7, ∑ e, τ i * ω w * W e * q i w e) ^ 2 ^ 7 := by
    simp only [y', ← sum_coe_sort (Dom b 7)]; exact id1
  refine ⟨univ.filter fun γ => ∑ j : Fin 8, γ ^ (j:ℕ) * y j = ∑ j : Fin 8, γ ^ (j:ℕ) * y' j,
    frob_top_roots v _ hv y y' id1 h7 _ (fun g hg => (mem_filter.1 hg).2), fun γ hγ c hc => ?_⟩
  obtain ⟨t1, t2⟩ := domain_sum_true (J := Fin 8) h (fun j => γ ^ (j:ℕ) * ∑ i, τ i ^ 2 ^ (j:ℕ) * θ i)
    (fun j w => ω w ^ 2 ^ (j:ℕ)) (fun j => ∑ e, C (W e ^ 2 ^ (j:ℕ)) * P e)
    (fun j => natDegree_sum_le_of_forall_le _ _ fun e _ => (natDegree_C_mul_le _ _).trans (hP e))
  refine domain_sum_coins h Ps hk hd c _ t1 ?_ _ fun z hz => ?_
  · rw [t2, hc]; intro e; apply hγ
    simp only [mem_filter, mem_univ, true_and, e, y', eval_finset_sum, eval_mul, eval_C, mul_assoc]
  · rw [(mem_filter.1 hz).2]
    simp only [eval_finset_sum, eval_mul, eval_C, sum_mul (s := (univ : Finset (Fin 8))),
      mul_sum (s := (univ : Finset E))]
    rw [sum_comm]; simp only [mul_assoc]

/-- **The mask step and the step after it, composed** (Cs = ∅: inner layer; Cs = constant bits: bottom layer, the
committed W is free on Cs). Any check Φ; ez = eq(rho_z, .). Off 24 al, off 254 t' the output claim is false. -/
theorem layer_mask_coins [Fintype K] {Z P : Type*} [Fintype Z] [Fintype P] [DecidableEq P]
    (L : Fin 25 × Z → P × Fin 128 → K) (ez : Z → K) (Cs : Finset (P × Fin 128)) (cst W : P × Fin 128 → K)
    (Φ : (Fin 25 → K) → K) (b : Fin 25 → K)
    (hv : Φ b ≠ Φ fun l => ∑ z, ez z * ∑ x, L (l, z) x * if x ∈ Cs then cst x else W x) :
    ∃ Bad : Finset K, #Bad ≤ 24 ∧ ∀ α ∉ Bad,
      let U : P × Fin 128 → K := fun x => ∑ a : Fin 25 × Z, L a x * (α ^ (a.1:ℕ) * ez a.2)
      ∀ h : ℤ → K, h 0 = ∑ l : Fin 25, α ^ (l:ℕ) * b l + ∑ x ∈ Cs, U x * cst x →
      #{t : K | t ≠ 0 ∧ ∑ i ∈ range (2*127+1), h ((i:ℤ) - (127:ℕ)) * t ^ ((i:ℤ) - (127:ℕ)) =
        ∑ p, (∑ β : Fin 128, (if (p, β) ∈ Cs then 0 else U (p, β)) * t⁻¹ ^ (β:ℕ)) *
          ∑ γ : Fin 128, t ^ (γ:ℕ) * W (p, γ)} ≤ 254 := by
  refine ⟨univ.filter fun α => ∑ l : Fin 25, α ^ (l:ℕ) * b l = ∑ l : Fin 25, α ^ (l:ℕ) *
      ∑ z, ez z * ∑ x, L (l, z) x * if x ∈ Cs then cst x else W x,
    batch (n := 24) _ _ (fun e => hv (congrArg Φ e)) _ (fun g hg => (mem_filter.1 hg).2), ?_⟩
  intro α hα U h h0
  refine two_sided_claim (n := 127) (fun p β => if (p, β) ∈ Cs then 0 else U (p, β)) (fun p γ => W (p, γ)) h ?_ _
    (fun t ht => (mem_filter.1 ht).2)
  have := mask_transpose L (fun a => α ^ (a.1:ℕ) * ez a.2) Cs cst W
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type (α₁ := P)] at this
  rw [h0, ← this]
  intro e; apply hα
  rw [mem_filter]; refine ⟨mem_univ _, (add_right_cancel e).trans ?_⟩
  simp only [mul_sum (s := (univ : Finset Z)), mul_assoc]

#print axioms batch
#print axioms sf7
#print axioms sf_deriv
#print axioms sf_nodal
#print axioms ker_sf
#print axioms basis_mul
#print axioms sum_Xp
#print axioms domain_sum_coins
#print axioms domain_sum_true
#print axioms lau_coeff
#print axioms two_sided_claim
#print axioms frobenius_chain_identity
#print axioms frob_top_roots
#print axioms fold_forced_roots
#print axioms mask_transpose
#print axioms cantor_exists
#print axioms layer_instance
#print axioms fold_round
#print axioms fold_Om
#print axioms layer_sum_coins
#print axioms layer_mask_coins
end SealLayers
