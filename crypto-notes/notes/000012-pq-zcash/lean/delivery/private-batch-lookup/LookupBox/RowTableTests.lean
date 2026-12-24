import Mathlib
import LookupBox.ByteCode
/-! Steps of the link and of the hash side of the tie, as algebra and counts. -/
open Polynomial Finset
namespace LookupBox.Tie

/-! ## the link's binary field GF(2^127), in which sums modulo P are written as products -/
def P : ℕ := 2 ^ 127 - 1
/-- 2^127 - 1 is prime. -/
theorem P_prime : P.Prime := (lucas_lehmer_sufficiency 127 (by simp) (by norm_num) : (mersenne 127).Prime)
theorem P_succ : P + 1 = 2 ^ 127 := by unfold P; norm_num
attribute [irreducible] P
instance : Fact P.Prime := ⟨P_prime⟩
noncomputable def f : (ZMod 2)[X] := X ^ 127 + X + 1
abbrev K' := AdjoinRoot f
noncomputable def t : K' := AdjoinRoot.root f
theorem f_monic : f.Monic := by unfold f; monicity!
theorem f_deg : f.natDegree = 127 := by unfold f; compute_degree!
instance : Nontrivial K' := AdjoinRoot.nontrivial f (by
  rw [degree_eq_natDegree f_monic.ne_zero, f_deg]; decide)
instance : CharP K' 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) K').injective 2
theorem two : (2 : K') = 0 := CharP.cast_eq_zero K' 2
theorem aeval_f {A : Type*} [CommRing A] [Algebra (ZMod 2) A] (x : A) : aeval x f = x ^ 127 + x + 1 := by
  have (n : ℕ) : aeval x (X ^ n + X + 1 : (ZMod 2)[X]) = x ^ n + x + 1 := by simp
  unfold f; exact this 127
attribute [irreducible] f
theorem t_eq : t ^ 127 + t + 1 = 0 := by rw [← aeval_f, t, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
theorem dbl (a : ℕ → K') (s u : ℕ) (h : ∀ n, a (n + s) = a (n + u) + a n) (n : ℕ) :
    a (n + 2 * s) = a (n + 2 * u) + a n := by
  have h1 := h (n + s); have h2 := h (n + u); have h3 := h n
  rw [show n + s + u = n + u + s by ring] at h1
  rw [show n + 2 * s = n + s + s by ring, show n + 2 * u = n + u + u by ring]
  linear_combination h1 + h2 + h3 + a (n + u) * two
theorem t_frob : t ^ 2 ^ 127 = t := by
  obtain ⟨a, ha⟩ : ∃ a : ℕ → K', ∀ n, a n = t ^ 2 ^ n := ⟨_, fun _ => rfl⟩
  have e : t ^ 128 = t ^ 2 + t := by linear_combination t * t_eq - (t ^ 2 + t) * two
  have h0 (n : ℕ) : a (n + 7) = a (n + 1) + a n := by
    rw [ha, ha, ha, pow_add, mul_comm, pow_mul, show 2 ^ 7 = 128 from rfl, e, add_pow_char_pow, ← pow_mul, pow_succ' 2 n]
  have h1 := dbl a _ _ h0; have h2 := dbl a _ _ h1; have h3 := dbl a _ _ h2; have h4 := dbl a _ _ h3
  have : a 127 = a 0 := by linear_combination h4 15 + h2 3 + h1 1 + h0 0 + (a 3 + a 1) * two
  rw [ha, ha, pow_zero, pow_one] at this; exact this
/-- t as a unit -/
noncomputable def g : K'ˣ := Units.mkOfMulEqOne t (t ^ 126 + 1) (by linear_combination t_eq - two)
/-- t has multiplicative order P. -/
theorem g_order : orderOf g = P := by
  apply orderOf_eq_prime
  · have : g ^ P * g = 1 * g := by
      rw [← pow_succ, P_succ, one_mul]; ext; rw [Units.val_pow_eq_pow_val]; exact t_frob
    exact mul_right_cancel this
  · intro h
    have : t = 1 := congrArg Units.val h
    have e := t_eq; rw [this, one_pow] at e
    exact one_ne_zero (α := K') (by linear_combination e - two)
/-- g^a = g^b iff a = b mod P, so a sum modulo P can be checked as a product in the binary field. -/
theorem g_inj (a b : ℤ) : g ^ a = g ^ b ↔ a ≡ b [ZMOD P] := by rw [zpow_eq_zpow_iff_modEq, g_order]
instance : Module.Finite (ZMod 2) K' := (AdjoinRoot.powerBasis' f_monic).finite
instance : Finite K' := Module.finite_of_finite (ZMod 2)
/-- K' has 2^127 elements. -/
theorem card_K : Nat.card K' = 2 ^ 127 := by
  rw [Module.natCard_eq_pow_finrank (K := ZMod 2), (AdjoinRoot.powerBasis' f_monic).finrank, AdjoinRoot.powerBasis'_dim, f_deg]
  simp
/-- every nonzero element of K' is a power of t -/
theorem g_gen (x : K') (hx : x ≠ 0) : ∃ i < P, x = ((g ^ i : K'ˣ) : K') := by
  let φ : Option (Fin P) → K' := fun o => o.elim 0 fun i => ((g ^ (i : ℕ) : K'ˣ) : K')
  have inj : Function.Injective φ := by
    rintro (_ | i) (_ | j) h
    · rfl
    · exact absurd h.symm (Units.ne_zero _)
    · exact absurd h (Units.ne_zero _)
    · have := pow_injOn_Iio_orderOf (x := g) (by rw [g_order]; exact i.2) (by rw [g_order]; exact j.2) (Units.ext h)
      rw [Fin.ext this]
  have := (inj.bijective_of_nat_card_le (by rw [card_K, ← P_succ]; simp)).2 x
  obtain ⟨_ | i, h⟩ := this
  · exact absurd h.symm hx
  · exact ⟨i, i.2, h.symm⟩
/-- K' is a field. -/
theorem K_field : IsField K' := ⟨exists_pair_ne _, mul_comm, fun {x} hx => by
  obtain ⟨i, _, rfl⟩ := g_gen x hx; exact ⟨_, Units.mul_inv _⟩⟩
theorem frob (x : K') : x ^ 2 ^ 127 = x := by
  rw [← P_succ]
  by_cases hx : x = 0
  · rw [hx, zero_pow (Nat.succ_ne_zero _)]
  obtain ⟨i, _, rfl⟩ := g_gen x hx
  rw [pow_succ, ← Units.val_pow_eq_pow_val, ← pow_mul, mul_comm i, pow_mul, ← g_order, pow_orderOf_eq_one]; simp

/-! ## rows in the exponent -/
/-- A nonzero integer polynomial with coefficients below p in size vanishes mod p on at most deg points. -/
theorem roots_le {p : ℕ} [Fact p.Prime] (Δ : ℤ[X]) (h0 : Δ ≠ 0) (hc : ∀ j, |Δ.coeff j| < p) (s : Finset ℕ)
    (hs : ∀ ζ ∈ s, ζ < p ∧ (p : ℤ) ∣ Δ.eval (ζ : ℤ)) : s.card ≤ Δ.natDegree := by
  have hm : Δ.map (Int.castRingHom (ZMod p)) ≠ 0 := fun e => h0 (Polynomial.ext fun j => by
    have := congrArg (coeff · j) e
    simp only [coeff_map, coeff_zero, eq_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd] at this
    exact Int.eq_zero_of_abs_lt_dvd this (hc j))
  refine le_trans ?_ (natDegree_map_le (f := Int.castRingHom (ZMod p)))
  rw [← card_image_of_injOn (f := fun ζ : ℕ => (ζ : ZMod p)) fun a ha b hb e => by
    have := (ZMod.natCast_eq_natCast_iff' a b p).1 e
    rwa [Nat.mod_eq_of_lt (hs a ha).1, Nat.mod_eq_of_lt (hs b hb).1] at this]
  refine card_le_degree_of_subset_roots fun x hx => ?_
  obtain ⟨ζ, hz, rfl⟩ := mem_image.1 hx
  rw [mem_roots hm, IsRoot.def, ← Int.cast_natCast, ← eq_intCast (Int.castRingHom (ZMod p)), eval_map, eval₂_hom, eq_intCast,
    ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact (hs ζ hz).2
/-- A nontrivial linear equation sum phi_j m_j = c (m_j in a vector space) holds on at most a 1/|S| share of S^V. -/
theorem affine_le {F V O : Type*} [Field F] [Fintype V] [DecidableEq V] [AddCommGroup O] [Module F O] (m : V → O) (c : O)
    (bad : m ≠ 0 ∨ c ≠ 0) (S : Finset F) (s : Finset (V → F)) (hs : ∀ φ ∈ s, (∀ j, φ j ∈ S) ∧ ∑ j, φ j • m j = c) :
    s.card * S.card ≤ S.card ^ Fintype.card V := by
  by_cases hm : m = 0
  · rw [eq_empty_of_forall_notMem (s := s) fun φ h => (bad.resolve_left (· hm)) (by simp [← (hs φ h).2, hm])]; simp
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hm
  rw [← card_product, ← card_univ, ← prod_const, ← Fintype.card_piFinset fun _ : V => S]
  refine card_le_card_of_injOn (fun x => Function.update x.1 j x.2) (fun x hx => Fintype.mem_piFinset.2 fun i => ?_) ?_
  · by_cases e : i = j
    · simpa [e] using (mem_product.1 hx).2
    · simpa [e] using (hs _ (mem_product.1 hx).1).1 i
  rintro ⟨φ, a⟩ h1 ⟨ψ, b⟩ h2 e
  have off (i) (hi : i ≠ j) : φ i = ψ i := by simpa [hi] using congrFun e i
  refine Prod.ext (funext fun i => ?_) (by simpa using congrFun e j)
  by_cases hi : i = j
  · have := (hs φ (mem_product.1 h1).1).2.trans (hs ψ (mem_product.1 h2).1).2.symm
    rw [← add_sum_erase _ _ (mem_univ j), ← add_sum_erase _ _ (mem_univ j), sum_congr rfl fun i h => by rw [off i (ne_of_mem_erase h)]] at this
    exact hi ▸ smul_left_injective F hj (add_right_cancel this)
  · exact off i hi
/-- the integer written by w bits -/
def val {w : ℕ} (b : Fin w → Bool) : ℕ := ∑ s, if b s then 2 ^ (s : ℕ) else 0
/-- an element: n integers given by bit planes of public weights om (2^s, or -2^s for a sign plane) -/
noncomputable def elt {n w : ℕ} (om : Fin w → ℤ) (u : Fin n → Fin w → Bool) : ℤ[X] :=
  ∑ j, C (∑ s, if u j s then om s else 0) * X ^ (j : ℕ)
/-- range is free: a value lies between the sum of the negative and of the positive weights -/
theorem plane_range {w : ℕ} (om : Fin w → ℤ) (b : Fin w → Bool) :
    ∑ s, min (om s) 0 ≤ (∑ s, if b s then om s else 0) ∧ (∑ s, if b s then om s else 0) ≤ ∑ s, max (om s) 0 :=
  ⟨sum_le_sum fun s _ => by split <;> simp, sum_le_sum fun s _ => by split <;> simp⟩
/-- y is forced by y_0 = g, y_(j+1) = y_j^zeta (in any monoid: sent words of K' are then units). -/
theorem y_forced {G : Type*} [Monoid G] {g : G} {y : ℕ → G} {ζ N : ℕ} (h0 : y 0 = g) (h : ∀ j < N, y (j + 1) = y j ^ ζ) :
    ∀ j ≤ N, y j = g ^ ζ ^ j
  | 0, _ => by simpa using h0
  | j + 1, hj => by rw [h j hj, y_forced h0 h j (by omega), ← pow_mul, pow_succ]
section
variable {G : Type*} [CommGroup G]
/-- a product tree: leaves x^(2^s) chosen by bits -/
def tree {w : ℕ} (x : G) (b : Fin w → Bool) : G := ∏ s, if b s then x ^ 2 ^ (s : ℕ) else 1
theorem tree_eq {w : ℕ} (x : G) (b : Fin w → Bool) : tree x b = x ^ val b := by
  rw [val, ← prod_pow_eq_pow_sum]; exact prod_congr rfl fun s _ => by split <;> simp
/-- G_u for a committed element, G_a for a public polynomial -/
def Gb {n w : ℕ} (y : ℕ → G) (om : Fin w → ℤ) (u : Fin n → Fin w → Bool) : G := ∏ j : Fin n, ∏ s, if u j s then y j ^ om s else 1
def Gp (y : ℕ → G) (a : ℤ[X]) : G := ∏ j ∈ a.support, y j ^ a.coeff j
theorem zpow_sum' {ι} (g : G) (s : Finset ι) (e : ι → ℤ) : ∏ i ∈ s, g ^ e i = g ^ ∑ i ∈ s, e i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s h ih => rw [prod_insert h, sum_insert h, ih, zpow_add]
theorem Gb_eq {g : G} {y : ℕ → G} {ζ n w : ℕ} (h : ∀ j ≤ n, y j = g ^ ζ ^ j) (om : Fin w → ℤ) (u : Fin n → Fin w → Bool) :
    Gb y om u = g ^ (elt om u).eval (ζ : ℤ) := by
  rw [elt, eval_finsetSum, ← zpow_sum']
  refine prod_congr rfl fun j _ => ?_
  rw [eval_mul, eval_C, eval_pow, eval_X, mul_comm, zpow_mul, ← Nat.cast_pow, zpow_natCast, ← h j j.2.le, ← zpow_sum']
  exact prod_congr rfl fun s _ => by split <;> simp
theorem Gp_eq {g : G} {y : ℕ → G} {ζ N : ℕ} (h : ∀ j ≤ N, y j = g ^ ζ ^ j) (a : ℤ[X]) (ha : a.natDegree ≤ N) :
    Gp y a = g ^ a.eval (ζ : ℤ) := by
  rw [eval_eq_sum, Polynomial.sum, ← zpow_sum']
  exact prod_congr rfl fun j hj => by
    rw [h j ((le_natDegree_of_mem_supp j hj).trans ha), ← zpow_natCast, ← zpow_mul]; congr 1; simp [mul_comm]
variable {ι : Type*} [Fintype ι] {n : ℕ} {w : ι → ℕ} (om : (i : ι) → Fin (w i) → ℤ)
/-- What the row test checks at the coin zeta for the row sum u_i a_i = c: some sent y and 127-bit exponents A satisfy every tree.
    (k and h are elements with a = -q, -(X^n + 1); an a_i that is itself committed has G_(a_i) = Gb = Gp once y is forced.) -/
def Pass (g : G) (u : (i : ι) → Fin n → Fin (w i) → Bool) (a : ι → ℤ[X]) (c : ℤ[X]) (ζ : ℕ) : Prop :=
  ∃ (y : ℕ → G) (A : ι → Fin 127 → Bool), y 0 = g ∧ (∀ j < n, y (j + 1) = y j ^ ζ) ∧ (∀ i, tree g (A i) = Gp y (a i)) ∧
    ∏ i, tree (Gb y (om i) (u i)) (A i) = Gp y c
theorem val_surj : ∀ (w x : ℕ), x < 2 ^ w → ∃ b : Fin w → Bool, val b = x
  | 0, x, h => ⟨fun _ => false, by simp [val]; omega⟩
  | w + 1, x, h => by
    by_cases c : x < 2 ^ w
    · obtain ⟨b, e⟩ := val_surj w x c
      exact ⟨Fin.snoc b false, by rw [← e]; simp [val, Fin.sum_univ_castSucc]⟩
    · obtain ⟨b, e⟩ := val_surj w (x - 2 ^ w) (by omega)
      refine ⟨Fin.snoc b true, ?_⟩
      have : val (Fin.snoc b true : Fin (w + 1) → Bool) = val b + 2 ^ w := by simp [val, Fin.sum_univ_castSucc]
      omega
/-- The trees pass exactly when the row vanishes at zeta mod P. -/
theorem pass_iff {g : G} (hg : orderOf g = P) (u : (i : ι) → Fin n → Fin (w i) → Bool) (a : ι → ℤ[X]) (c : ℤ[X])
    (ha : ∀ i, (a i).natDegree ≤ n) (hc : c.natDegree ≤ n) (ζ : ℕ) :
    Pass om g u a c ζ ↔ (P : ℤ) ∣ (c - ∑ i, elt (om i) (u i) * a i).eval (ζ : ℤ) := by
  have key (y : ℕ → G) (A : ι → Fin 127 → Bool) (hy : ∀ j ≤ n, y j = g ^ ζ ^ j) (hA : ∀ i, tree g (A i) = Gp y (a i)) :
      (∏ i, tree (Gb y (om i) (u i)) (A i) = Gp y c) ↔ (P : ℤ) ∣ (c - ∑ i, elt (om i) (u i) * a i).eval (ζ : ℤ) := by
    have : ∏ i, tree (Gb y (om i) (u i)) (A i) = g ^ (∑ i, elt (om i) (u i) * a i).eval (ζ : ℤ) := by
      rw [eval_finsetSum, ← zpow_sum']
      refine prod_congr rfl fun i _ => ?_
      have := hA i
      rw [tree_eq, Gp_eq hy _ (ha i)] at this
      rw [tree_eq, Gb_eq hy, eval_mul, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, this, ← zpow_mul, mul_comm]
    rw [this, Gp_eq hy c hc, zpow_eq_zpow_iff_modEq, hg, Int.modEq_iff_dvd, eval_sub]
  constructor
  · rintro ⟨y, A, h0, h1, h2, h3⟩; exact (key y A (y_forced h0 h1) h2).1 h3
  · intro h
    have hP : (0 : ℤ) < P := by exact_mod_cast P_prime.pos
    choose A hA using fun i => val_surj 127 ((a i).eval (ζ : ℤ) % P).toNat (by
      have := Int.emod_lt_of_pos ((a i).eval (ζ : ℤ)) hP
      rw [← P_succ]; omega)
    have h2 (i) : tree g (A i) = Gp (fun j => g ^ ζ ^ j) (a i) := by
      rw [tree_eq, Gp_eq (fun _ _ => rfl) _ (ha i), hA, ← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg _ hP.ne'), ← hg,
        zpow_mod_orderOf]
    exact ⟨_, A, by simp, fun j _ => by rw [← pow_mul, pow_succ], h2, (key _ A (fun _ _ => rfl) h2).2 h⟩
theorem coeff_le {w : ℕ} (om : Fin w → ℤ) (u : Fin n → Fin w → Bool) (a : ℤ[X]) (j : ℕ) :
    |(elt om u * a).coeff j| ≤ (∑ s, |om s|) * ∑ k ∈ a.support, |a.coeff k| := by
  have h0 : 0 ≤ ∑ s, |om s| := by positivity
  have e (x : ℕ) : |(elt om u).coeff x| ≤ ∑ s, |om s| := by
    rw [elt, finsetSum_coeff]; simp only [coeff_C_mul_X_pow]
    by_cases h : x < n
    · rw [sum_eq_single ⟨x, h⟩ (fun b _ hb => ite_eq_right fun e => hb (Fin.ext e.symm)) (by simp), ite_eq_left rfl]
      exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun s _ => by split <;> simp)
    · rw [sum_eq_zero fun (b : Fin n) _ => ite_eq_right fun e : x = b.1 => h (e ▸ b.2)]; simpa using h0
  nth_rewrite 1 [a.as_sum_support_C_mul_X_pow]
  rw [mul_sum, finsetSum_coeff, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => ?_)
  rw [mul_left_comm, coeff_C_mul, abs_mul, mul_comm, coeff_mul_X_pow']
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  split
  · exact e _
  · simpa using h0
theorem elt_deg {w : ℕ} (om : Fin w → ℤ) (u : Fin n → Fin w → Bool) : (elt om u).natDegree ≤ n - 1 :=
  natDegree_sum_le_of_forall_le _ _ fun j _ => (natDegree_C_mul_X_pow_le _ _).trans (by have := j.2; omega)
/-- the shape of a row: degrees <= n, and weights and l1 sizes that keep every sum below P whatever the bits -/
def Fits (n : ℕ) (a : ι → ℤ[X]) (c : ℤ[X]) : Prop := (∀ i, (a i).natDegree ≤ n) ∧ c.natDegree ≤ n ∧ ∃ γ : ℤ,
  (∀ j, |c.coeff j| ≤ γ) ∧ γ + ∑ i, (∑ s, |om i s|) * ∑ k ∈ (a i).support, |(a i).coeff k| < P
theorem Fits.small {a : ι → ℤ[X]} {c : ℤ[X]} (h : Fits om n a c) (hn : 0 < n) (u : (i : ι) → Fin n → Fin (w i) → Bool) :
    (∀ j, |(c - ∑ i, elt (om i) (u i) * a i).coeff j| < P) ∧ (c - ∑ i, elt (om i) (u i) * a i).natDegree ≤ 2 * n - 1 := by
  obtain ⟨ha, hc, γ, hγ, hP⟩ := h
  refine ⟨fun j => ?_, (natDegree_sub_le _ _).trans (max_le (by omega)
    (natDegree_sum_le_of_forall_le _ _ fun i _ => natDegree_mul_le.trans ?_))⟩
  · rw [coeff_sub, finsetSum_coeff]
    exact lt_of_le_of_lt ((abs_sub _ _).trans (add_le_add (hγ j) ((abs_sum_le_sum_abs _ _).trans
      (sum_le_sum fun i _ => coeff_le _ (u i) (a i) j)))) hP
  · have := elt_deg (om i) (u i); have := ha i; omega
/-- Rows joined in the exponent: row 0 plus eta_h times row h; one false row passes for at most a 2n/P share of the coins (zeta, eta). -/
theorem false_rows {g : G} (hg : orderOf g = P) (hn : 0 < n) {r : ℕ} (u : (i : ι) → Fin n → Fin (w i) → Bool)
    (a : Fin (r + 1) → ι → ℤ[X]) (c : Fin (r + 1) → ℤ[X]) (fit : ∀ h, Fits om n (a h) (c h)) (h0 : Fin (r + 1))
    (bad : ∑ i, elt (om i) (u i) * a h0 i ≠ c h0) (s : Finset (ZMod P × (Fin r → ZMod P)))
    (hs : ∀ x ∈ s, Pass om g u (fun i => a 0 i + ∑ h, C ((x.2 h).val : ℤ) * a h.succ i) (c 0 + ∑ h, C ((x.2 h).val : ℤ) * c h.succ) x.1.val) :
    s.card ≤ 2 * n * P ^ r := by
  classical
  obtain ⟨D, hD⟩ : ∃ D : Fin (r + 1) → ℤ[X], ∀ h, D h = c h - ∑ i, elt (om i) (u i) * a h i := ⟨_, fun _ => rfl⟩
  have dg (p : Fin (r + 1) → ℤ[X]) (hp : ∀ h, (p h).natDegree ≤ n) (e : Fin r → ℤ) : (p 0 + ∑ h, C (e h) * p h.succ).natDegree ≤ n :=
    (natDegree_add_le _ _).trans (max_le (hp 0) (natDegree_sum_le_of_forall_le _ _ fun h _ => (natDegree_C_mul_le _ _).trans (hp _)))
  let v (ζ : ZMod P) (h) : ZMod P := ((D h).eval (ζ.val : ℤ) : ℤ)
  have key (x) (hx : x ∈ s) : ∑ h, x.2 h * v x.1 h.succ = -v x.1 0 := by
    have := (pass_iff om hg u _ _ (fun i => dg (a · i) (fun h => (fit h).1 i) _) (dg c (fun h => (fit h).2.1) _) _).1 (hs x hx)
    rw [show c 0 + ∑ h, C ((x.2 h).val : ℤ) * c h.succ - ∑ i, elt (om i) (u i) * (a 0 i + ∑ h, C ((x.2 h).val : ℤ) * a h.succ i) =
      D 0 + ∑ h, C ((x.2 h).val : ℤ) * D h.succ by
        simp only [hD, mul_add, mul_sub, mul_sum, sum_add_distrib, sum_sub_distrib, mul_left_comm (elt _ _)]
        rw [sum_comm (s := univ (α := ι))]; ring, ← ZMod.intCast_zmod_eq_zero_iff_dvd, eval_add, eval_finsetSum] at this
    simp only [eval_mul, eval_C, Int.cast_add, Int.cast_sum, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val] at this
    exact eq_neg_of_add_eq_zero_right this
  have hZ : (univ.filter (v · h0 = 0)).card ≤ 2 * n - 1 := by
    rw [← card_image_of_injective _ (ZMod.val_injective P)]
    refine (roots_le (p := P) (D h0) (hD _ ▸ sub_ne_zero.2 bad.symm) (hD _ ▸ ((fit h0).small om hn u).1) _ fun ζ h => ?_).trans
      (hD _ ▸ ((fit h0).small om hn u).2)
    obtain ⟨ζ, h', rfl⟩ := mem_image.1 h
    exact ⟨ζ.val_lt, (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (mem_filter.1 h').2⟩
  have h1 : (s.filter (v ·.1 h0 = 0)).card ≤ (2 * n - 1) * P ^ r :=
    (card_le_card (t := univ.filter (v · h0 = 0) ×ˢ univ) fun x hx => by simpa using (mem_filter.1 hx).2).trans
      (by rw [card_product]; exact Nat.mul_le_mul hZ (by simp))
  have h2 : (s.filter (¬ v ·.1 h0 = 0)).card * P ≤ P ^ r * P := by
    rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := univ) fun _ _ => mem_univ _, sum_mul]
    refine (sum_le_card_nsmul _ _ (P ^ r) fun ζ _ => ?_).trans (by simp [mul_comm])
    by_cases hz : v ζ h0 = 0
    · rw [filter_eq_empty_iff.2 fun x hx e => ?_]; · simp
      exact (mem_filter.1 hx).2 (e ▸ hz)
    rw [← card_image_of_injOn (f := Prod.snd) fun x hx y hy e => Prod.ext ((mem_filter.1 hx).2.trans (mem_filter.1 hy).2.symm) e]
    have := affine_le (fun h : Fin r => v ζ h.succ) (-v ζ 0) (by
      by_contra! k; revert hz; refine h0.cases ?_ fun h => ?_
      · simpa using k.2
      · simpa using congrFun k.1 h) univ (((s.filter (¬ v ·.1 h0 = 0)).filter (·.1 = ζ)).image Prod.snd) fun η h => ⟨by simp, by
        obtain ⟨x, hx, rfl⟩ := mem_image.1 h
        obtain ⟨hx', rfl⟩ := mem_filter.1 hx
        exact key x (mem_filter.1 hx').1⟩
    simpa using this
  have h2 := Nat.le_of_mul_le_mul_right h2 P_prime.pos
  rw [← card_filter_add_card_filter_not (v ·.1 h0 = 0), show 2 * n = 2 * n - 1 + 1 by omega, add_mul, one_mul]
  exact add_le_add h1 h2
/-- The table part of the noise-free row as nested powers: prod_c (prod_r Y_r^D[r,c])^(e_c) = g^(sum_r w_r D_r(zeta)). -/
theorem tower {ρ : Type*} [Fintype ρ] (g : G) (w : ρ → ℤ) (D : ρ → Fin n → ℤ) (e : Fin n → ℕ) (ζ : ℕ) (he : ∀ c, g ^ e c = g ^ ζ ^ (c : ℕ)) :
    ∏ c, (∏ r, (g ^ w r) ^ D r c) ^ e c = g ^ ∑ r, w r * ∑ c, D r c * (ζ : ℤ) ^ (c : ℕ) := by
  simp only [mul_sum, ← mul_assoc]
  rw [sum_comm, ← zpow_sum']
  refine prod_congr rfl fun c _ => ?_
  simp only [← zpow_mul]
  rw [zpow_sum', ← sum_mul, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, he, mul_comm, zpow_mul, ← Nat.cast_pow, zpow_natCast]
/-- A true row passes at every coin. -/
theorem true_row {g : G} (hg : orderOf g = P) (u : (i : ι) → Fin n → Fin (w i) → Bool) (a : ι → ℤ[X]) (c : ℤ[X])
    (ha : ∀ i, (a i).natDegree ≤ n) (hc : c.natDegree ≤ n) (ok : ∑ i, elt (om i) (u i) * a i = c) (ζ : ℕ) : Pass om g u a c ζ :=
  (pass_iff om hg u a c ha hc ζ).2 (by simp [ok])
end
/-- A row p = w + q k + (X^n + 1) h with deg w < n fixes the coefficients of w mod q (w = W phi mod q in one kind of row, w = 0 in the other). -/
theorem row_coeff (q n : ℕ) (hn : n ≠ 0) (p w k h : ℤ[X]) (hw : w.degree < n) (e : p = w + C (q : ℤ) * k + (X ^ n + 1) * h) (i : ℕ) :
    (p %ₘ (X ^ n + 1)).coeff i ≡ w.coeff i [ZMOD q] := by
  have m : (X ^ n + 1 : ℤ[X]).Monic := monic_X_pow_add_C 1 hn
  have d : (X ^ n + 1 : ℤ[X]).degree = n := degree_X_pow_add_C (Nat.pos_of_ne_zero hn) 1
  rw [e, add_modByMonic, add_modByMonic, (modByMonic_eq_zero_iff_dvd m).2 (dvd_mul_right _ _), add_zero,
    (modByMonic_eq_self_iff m).2 (d ▸ hw), ← smul_eq_C_mul, smul_modByMonic, coeff_add, coeff_smul]
  simp

/-! ## the xi-test -/
/-- extension of a vector on [0, n) to all exponents by X^n = -1 -/
def sx {R : Type*} [Neg R] (n : ℕ) (v : ℕ → R) (i : ℕ) : R := if i / n % 2 = 0 then v (i % n) else -v (i % n)
section
variable {R : Type*} [CommRing R] {n : ℕ}
theorem sx_add (hn : 0 < n) (v : ℕ → R) (i k : ℕ) : sx n v (i + n * k) = (-1) ^ k * sx n v i := by
  rw [sx, sx, Nat.add_mul_div_left _ _ hn, Nat.add_mul_mod_self_left, neg_one_pow_eq_pow_mod_two]
  rcases Nat.mod_two_eq_zero_or_one k with a | a <;> rcases Nat.mod_two_eq_zero_or_one (i / n) with b | b <;>
    simp [Nat.add_mod, a, b]
theorem sx_lt (v : ℕ → R) {i : ℕ} (h : i < n) : sx n v i = v i := by simp [sx, Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h]
/-- Z(i) = (X^i mod X^n + 1)(zeta) -/
theorem Z_eq [Nontrivial R] (hn : 0 < n) (ζ : R) (i : ℕ) : (X ^ i %ₘ (X ^ n + 1)).eval ζ = sx n (ζ ^ ·) i := by
  have m : (X ^ n + 1 : R[X]).Monic := by simpa using monic_X_pow_add_C (1 : R) hn.ne'
  have d : (X ^ n + 1 : R[X]).degree = n := by simpa using degree_X_pow_add_C hn (1 : R)
  have : (X ^ i : R[X]) %ₘ (X ^ n + 1) = (C ((-1) ^ (i / n)) * X ^ (i % n)) %ₘ (X ^ n + 1) := modByMonic_eq_of_dvd_sub m (by
    nth_rewrite 1 [← Nat.div_add_mod i n]
    rw [pow_add, pow_mul, ← sub_mul, map_pow, map_neg, map_one, ← sub_neg_eq_add]
    exact (sub_dvd_pow_sub_pow _ _ _).mul_right _)
  rw [this, (modByMonic_eq_self_iff m).2 ((degree_C_mul_X_pow_le _ _).trans_lt (d ▸ by exact_mod_cast Nat.mod_lt i hn))]
  nth_rewrite 3 [← Nat.mod_add_div i n]
  rw [sx_add hn, sx_lt _ (Nat.mod_lt i hn)]; simp
/-- The recurrence T_i = z_i + xi T(5i) on [0, n) forces (1 - xi^h) T(i) = sum_l xi^l Z(5^l i). -/
theorem T_forced (hn : 0 < n) {h : ℕ} (h5 : 5 ^ h ≡ 1 [MOD 2 * n]) (z T : ℕ → R) (ξ : R) (rec : ∀ i < n, T i = z i + ξ * sx n T (5 * i))
    (i : ℕ) : (1 - ξ ^ h) * sx n T i = ∑ l ∈ range h, ξ ^ l * sx n z (5 ^ l * i) := by
  have a (i) : sx n T i = sx n z i + ξ * sx n T (5 * i) := by
    have l := Nat.mod_lt i hn
    rw [← Nat.mod_add_div i n, mul_add, mul_left_comm, sx_add hn, sx_add hn, sx_add hn, sx_lt _ l, sx_lt _ l, rec _ l, pow_mul,
      show (-1 : R) ^ 5 = -1 by norm_num]; ring
  have b (k) : sx n T i = ∑ l ∈ range k, ξ ^ l * sx n z (5 ^ l * i) + ξ ^ k * sx n T (5 ^ k * i) := by
    induction k with
    | zero => simp
    | succ k ih => rw [ih, sum_range_succ, a (5 ^ k * i), ← mul_assoc 5, ← pow_succ']; ring
  obtain ⟨c, hc⟩ := (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by norm_num))).1 h5.symm
  have e : sx n T (5 ^ h * i) = sx n T i := by
    rw [show 5 ^ h * i = i + n * (2 * (c * i)) by
      rw [← Nat.sub_add_cancel (Nat.one_le_pow h 5 (by norm_num)), hc]; ring, sx_add hn, pow_mul]; simp
  linear_combination b h + ξ ^ h * e
end
/-- a -> g^a on Z/P -/
noncomputable def ex (a : ZMod P) : K' := t ^ a.val
theorem t_order : orderOf t = P := (orderOf_units (y := g)).trans g_order
theorem ex_nat (a : ℕ) : ex a = t ^ a := by rw [ex, ZMod.val_natCast, ← t_order, pow_mod_orderOf]
theorem ex_add (a b : ZMod P) : ex (a + b) = ex a * ex b := by rw [ex, ZMod.val_add, ex, ex, ← pow_add, ← pow_mod_orderOf t (_ + _), t_order]
theorem ex_pow (a : ZMod P) (k : ℕ) : ex a ^ k = ex (a * k) := by rw [ex, ← pow_mul, ← ex_nat]; simp
theorem ex_inj : Function.Injective ex := fun a b e => ZMod.val_injective P
  (pow_injOn_Iio_orderOf (by rw [t_order]; exact a.val_lt) (by rw [t_order]; exact b.val_lt) e)
theorem ex_ne (a : ZMod P) : ex a ≠ 0 := (g ^ a.val).ne_zero
theorem ex_sum {ι : Type*} (s : Finset ι) (a : ι → ZMod P) : ∏ i ∈ s, ex (a i) = ex (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ex]
  | insert a s h ih => rw [prod_insert h, sum_insert h, ih, ex_add]
/-- xi^(2^a) = 1 mod P has two roots -/
theorem two_values (ξ : ZMod P) : ∀ a, ξ ^ 2 ^ a = 1 → ξ = 1 ∨ ξ = -1
  | 0, h => .inl (by simpa using h)
  | a + 1, h => (two_values (ξ ^ 2) a (by rwa [← pow_mul, ← pow_succ'])).elim sq_eq_one_iff.1 fun e =>
    absurd (by have := P_succ; omega) (ZMod.mod_four_ne_three_of_sq_eq_neg_one e)
/-- a 127-bit word, complemented when X^j wraps an odd number of times -/
def sg (n j a : ℕ) : ℕ := if j / n % 2 = 0 then a else P - a
/-- The first tests, on T, t and x, and the second test for one (d, s); c = 1 or 2n - 1; y, Y are the true tables; t, x are ANY words of K'. -/
def XiPass (n h c ζ : ℕ) (w : ℕ → ZMod P) (E : ℕ → ℕ) (ξ : ℕ) : Prop := ∃ (T : ℕ → ℕ) (tt x : ℕ → K'), (∀ i, T i ≤ P) ∧
  (∀ i < n, t ^ T i = tt i) ∧ (∀ i < n, tt i = t ^ ζ ^ i * tt (5 * i % n) ^ sg n (5 * i) ξ) ∧ (∀ l < h - 1, x (l + 1) = x l ^ ξ) ∧
  x 0 = t * x (h - 1) ^ ξ ∧ ∏ l ∈ range h, x l ^ E l = ∏ i ∈ range n, ex (w i) ^ sg n (c * i) (T (c * i % n))
/-- E*[2l + s] = tau(w)(zeta), tau = X -> X^(c 5^l) -/
def Est (n c ζ : ℕ) (w : ℕ → ZMod P) (l : ℕ) : ZMod P := ∑ i ∈ range n, w i * sx n ((ζ : ZMod P) ^ ·) (5 ^ l * (c * i))
theorem sg_cast {n j a : ℕ} (h : a ≤ P) : (sg n j a : ZMod P) = sx n (fun _ => (a : ZMod P)) j := by
  unfold sg sx; split <;> simp [Nat.cast_sub h]
theorem xi_key {n h c ζ : ℕ} (hn : 0 < n) (hh : 0 < h) (h5 : 5 ^ h ≡ 1 [MOD 2 * n]) {w : ℕ → ZMod P} {E : ℕ → ℕ} {ξ : ℕ} (hξ : ξ ≤ P)
    (H : XiPass n h c ζ w E ξ) : ∑ l ∈ range h, (E l : ZMod P) * ξ ^ l = ∑ l ∈ range h, Est n c ζ w l * ξ ^ l := by
  obtain ⟨T, tt, x, hT, h1, h2, h3, h4, h6⟩ := H
  have F := T_forced hn h5 ((ζ : ZMod P) ^ ·) (fun i => (T i : ZMod P)) ξ fun i hi => ex_inj (by
    rw [ex_nat, h1 i hi, h2 i hi, ← h1 _ (Nat.mod_lt _ hn), ex_add, ← ex_nat, ← ex_nat, ex_pow, sg_cast hξ, Nat.cast_pow]
    congr 2; unfold sx; split <;> ring)
  obtain ⟨S, hS⟩ : ∃ S, S = ∑ i ∈ range n, w i * sx n (fun i => (T i : ZMod P)) (c * i) := ⟨_, rfl⟩
  have R : (1 - (ξ : ZMod P) ^ h) * S = ∑ l ∈ range h, Est n c ζ w l * ξ ^ l := by
    simp only [hS, Est, mul_sum, sum_mul, mul_left_comm _ (w _), F]
    rw [sum_comm]; exact sum_congr rfl fun l _ => sum_congr rfl fun i _ => by ring
  rw [show ∏ i ∈ range n, ex (w i) ^ sg n (c * i) (T (c * i % n)) = ex S by
    rw [hS, ← ex_sum]; exact prod_congr rfl fun i _ => by rw [ex_pow, sg_cast (hT _)]; rfl] at h6
  have X := y_forced (y := x) rfl h3
  rw [prod_congr rfl fun l hl => by rw [X l (by have := mem_range.1 hl; omega), ← pow_mul], prod_pow_eq_pow_sum] at h6
  rw [X _ le_rfl, ← pow_mul, ← pow_succ, Nat.sub_add_cancel hh] at h4
  have e : ((∑ l ∈ range h, ξ ^ l * E l : ℕ) : ZMod P) = ∑ l ∈ range h, (E l : ZMod P) * ξ ^ l := by simp [mul_comm]
  rw [← R, ← e]
  by_cases h0 : x 0 = 0
  · by_cases z : ∑ l ∈ range h, ξ ^ l * E l = 0
    · rw [z, pow_zero, ← pow_zero t, ← ex_nat] at h6; rw [z, ← ex_inj h6]; simp
    · rw [h0, zero_pow z] at h6; exact absurd h6.symm (ex_ne S)
  obtain ⟨a, -, ha⟩ := g_gen _ h0
  have ha : x 0 = ex a := ha.trans (ex_nat a).symm
  rw [ha, ex_pow] at h4 h6
  rw [← pow_one t, ← ex_nat, ← ex_add] at h4
  have h4 := ex_inj h4
  rw [← ex_inj h6]; push_cast at h4 ⊢
  linear_combination (-∑ l ∈ range h, (ξ : ZMod P) ^ l * E l) * h4

/-! ## multilinear extensions, Frobenius, projection -/
def mle {R : Type*} [CommRing R] {m : ℕ} (G : (Fin m → Bool) → R) (r : Fin m → R) : R :=
  ∑ x, (∏ i, if x i then r i else 1 - r i) * G x
/-- Ring maps commute with multilinear extensions. -/
theorem map_mle {R S F : Type*} [CommRing R] [CommRing S] [FunLike F R S] [RingHomClass F R S] (φ : F) {m : ℕ}
    (G : (Fin m → Bool) → R) (r : Fin m → R) : φ (mle G r) = mle (fun x => φ (G x)) fun i => φ (r i) := by
  simp [mle, apply_ite φ]
/-- mle extends G -/
theorem mle_cube {R : Type*} [CommRing R] {m : ℕ} (G : (Fin m → Bool) → R) (x : Fin m → Bool) :
    mle G (fun i => if x i then 1 else 0) = G x := by
  rw [mle, sum_eq_single x]
  · rw [prod_eq_one fun i _ => by cases x i <;> simp, one_mul]
  · intro y _ h
    obtain ⟨i, hi⟩ := Function.ne_iff.1 h
    rw [prod_eq_zero (mem_univ i), zero_mul]
    revert hi; cases x i <;> cases y i <;> simp
  · simp
/-- A layer of a product tree is an eq-sum of two extensions; leaves (y if bit else 1) are 1 + bit (y - 1). -/
theorem mle_layer {R : Type*} [CommRing R] {m : ℕ} (A B : (Fin m → Bool) → R) (r : Fin m → R) : mle (fun x => A x * B x) r =
    ∑ x : Fin m → Bool, (∏ i, if x i then r i else 1 - r i) * (mle A (fun i => if x i then 1 else 0) * mle B fun i => if x i then 1 else 0) := by
  simp only [mle_cube]; rfl
theorem mle_leaf {R : Type*} [CommRing R] {m : ℕ} (b : (Fin m → Bool) → Bool) (y : (Fin m → Bool) → R) (r : Fin m → R) :
    mle (fun x => if b x then y x else 1) r = 1 + mle (fun x => (if b x then 1 else 0) * (y x - 1)) r := by
  have : ∑ x : Fin m → Bool, ∏ i, (if x i then r i else 1 - r i) = 1 := by
    rw [← Fintype.prod_sum fun i (c : Bool) => if c then r i else 1 - r i]; simp
  rw [mle, mle]; nth_rewrite 3 [← this]; rw [← sum_add_distrib]
  exact sum_congr rfl fun x _ => by split <;> ring
/-- A claim on G^(2^s) at r is a claim on G at r^(2^-s). -/
theorem frob_claim {m s : ℕ} (hs : s ≤ 127) (G : (Fin m → Bool) → K') (r : Fin m → K') (v : K') :
    mle (fun x => G x ^ 2 ^ s) r = v ↔ mle G (fun i => r i ^ 2 ^ (127 - s)) = v ^ 2 ^ (127 - s) := by
  have a (x : K') : (x ^ 2 ^ s) ^ 2 ^ (127 - s) = x := by rw [← pow_mul, ← pow_add, Nat.add_sub_cancel' hs, frob]
  have b (x : K') : (x ^ 2 ^ (127 - s)) ^ 2 ^ s = x := by rw [← pow_mul, ← pow_add, Nat.sub_add_cancel hs, frob]
  have e := map_mle (iterateFrobenius K' 2 (127 - s)) (fun x => G x ^ 2 ^ s) r
  simp only [iterateFrobenius_def, a] at e
  rw [← e]
  exact ⟨fun h => by rw [h], fun h => by rw [← b v, ← h, b]⟩
theorem mle_deg {R : Type*} [CommRing R] {m d : ℕ} (b : (Fin m → Bool) → R) (r : Fin m → R[X]) (hr : ∀ i, (r i).natDegree ≤ d) :
    (mle (fun x => C (b x)) r).natDegree ≤ d * m := by
  refine natDegree_sum_le_of_forall_le _ _ fun x _ => (natDegree_mul_C_le _ _).trans ((natDegree_prod_le _ _).trans ?_)
  refine (sum_le_card_nsmul _ _ d fun i _ => ?_).trans (by simp [mul_comm])
  split
  · exact hr i
  · exact (natDegree_sub_le _ _).trans (max_le (by simp) (hr i))
/-- Projection, soundness: a false claim bits~(r) = v in K' passes on at most max(126 m, 127 + deg Q) points tau of K. -/
theorem proj_sound {K : Type*} [Field K] [Algebra (ZMod 2) K] {m : ℕ} (b : (Fin m → Bool) → ZMod 2) (r : Fin m → (ZMod 2)[X])
    (v Q : (ZMod 2)[X]) (hr : ∀ i, (r i).natDegree ≤ 126) (hv : v.natDegree ≤ 126)
    (bad : mle (fun x => algebraMap _ K' (b x)) (fun i => aeval t (r i)) ≠ aeval t v) (s : Finset K)
    (hs : ∀ τ ∈ s, mle (fun x => algebraMap _ K (b x)) (fun i => aeval τ (r i)) = aeval τ v + (τ ^ 127 + τ + 1) * aeval τ Q) :
    s.card ≤ max (126 * m) (127 + Q.natDegree) := by
  obtain ⟨D, hD⟩ : ∃ D, D = mle (fun x => C (b x)) r - (v + f * Q) := ⟨_, rfl⟩
  have h0 : D ≠ 0 := fun e => bad (by
    have := congrArg (aeval t) (sub_eq_zero.1 (hD ▸ e))
    rw [map_mle, map_add, map_mul, aeval_f, t_eq, zero_mul, add_zero] at this
    simpa only [aeval_C] using this)
  have hd : D.natDegree ≤ max (126 * m) (127 + Q.natDegree) := hD ▸ (natDegree_sub_le _ _).trans
    (max_le_max (mle_deg b r hr) ((natDegree_add_le _ _).trans (max_le (by omega) (natDegree_mul_le.trans (by rw [f_deg])))))
  refine le_trans (card_le_degree_of_subset_roots (p := D.map (algebraMap _ K)) fun τ h => ?_) (natDegree_map_le.trans hd)
  rw [mem_roots (Polynomial.map_ne_zero h0), IsRoot.def, eval_map_algebraMap, hD, map_sub, map_mle, map_add, map_mul, aeval_f, ← hs τ h]
  simp only [aeval_C, sub_self]
/-- Projection, completeness: a true claim has a quotient Q of degree <= 126 m - 127 that passes at every tau. -/
theorem proj_complete {m : ℕ} (b : (Fin m → Bool) → ZMod 2) (r : Fin m → (ZMod 2)[X])
    (v : (ZMod 2)[X]) (hr : ∀ i, (r i).natDegree ≤ 126) (hv : v.natDegree ≤ 126)
    (ok : mle (fun x => algebraMap _ K' (b x)) (fun i => aeval t (r i)) = aeval t v) :
    ∃ Q : (ZMod 2)[X], Q.natDegree ≤ 126 * m - 127 ∧ ∀ (K : Type) [Field K] [Algebra (ZMod 2) K] (τ : K),
      mle (fun x => algebraMap _ K (b x)) (fun i => aeval τ (r i)) = aeval τ v + (τ ^ 127 + τ + 1) * aeval τ Q := by
  obtain ⟨Q, hQ⟩ : f ∣ mle (fun x => C (b x)) r - v := by
    rw [← AdjoinRoot.mk_eq_zero, ← AdjoinRoot.aeval_eq, map_sub, map_mle]
    simp only [aeval_C]; exact sub_eq_zero.2 ok
  refine ⟨Q, ?_, fun K _ _ τ => ?_⟩
  · by_cases h : Q = 0
    · simp [h]
    have := (natDegree_sub_le _ _).trans (max_le_max (mle_deg b r hr) hv)
    rw [hQ, f_monic.natDegree_mul' h, f_deg] at this; omega
  · have := congrArg (aeval τ) hQ
    rw [map_sub, map_mle, map_mul, aeval_f] at this
    simp only [aeval_C] at this; rw [← this]; ring
/-- every element of K' has a lift of degree <= 126 -/
theorem lift_deg (x : K') : ∃ r : (ZMod 2)[X], r.natDegree ≤ 126 ∧ aeval t r = x := by
  obtain ⟨r, rfl⟩ := AdjoinRoot.mk_surjective x
  refine ⟨r %ₘ f, ?_, ?_⟩
  · have := natDegree_modByMonic_lt r f_monic (fun e => by have := f_deg; rw [e] at this; simp at this)
    rw [f_deg] at this; omega
  · rw [t, AdjoinRoot.aeval_eq, AdjoinRoot.mk_eq_mk]
    exact ⟨-(r /ₘ f), by have := modByMonic_add_div r f; linear_combination this⟩

/-! ## rounds, multisets, fold -/
/-- One sumcheck round, any consistency test ck (p(0) + p(1), or (1 - r)p(0) + r p(1)): a false claim c with a sent polynomial
    of degree <= d is undoomed by at most d coins. -/
theorem round_le {K : Type*} [CommRing K] [IsDomain K] {d : ℕ} (ck : K[X] → K) (p0 p : K[X]) (h0 : p0.natDegree ≤ d) (h : p.natDegree ≤ d)
    (c : K) (bad : ck p0 ≠ c) (chk : ck p = c) (s : Finset K) (hs : ∀ r ∈ s, p.eval r = p0.eval r) : s.card ≤ d := by
  have : p - p0 ≠ 0 := sub_ne_zero.2 fun e => bad (e ▸ chk)
  refine (card_le_degree_of_subset_roots (p := p - p0) fun r hr => ?_).trans ((natDegree_sub_le _ _).trans (max_le h h0))
  rw [mem_roots this, IsRoot.def, eval_sub, hs r hr, sub_self]
instance : IsDomain K' := K_field.isDomain
/-- A coin of m variables at once: two different tables have equal extensions on at most an m/|S| share of S^m. -/
theorem mle_le {K : Type*} [CommRing K] [IsDomain K] {m : ℕ} (A B : (Fin m → Bool) → K) (bad : A ≠ B) (S : Finset K)
    (s : Finset (Fin m → K)) (hs : ∀ r ∈ s, (∀ i, r i ∈ S) ∧ mle A r = mle B r) : s.card * S.card ≤ m * S.card ^ m := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp
  have hS : (0 : ℚ≥0) < S.card := by exact_mod_cast hS.card_pos
  let p : MvPolynomial (Fin m) K := mle (fun x => .C (A x - B x)) .X
  have ev (r) : MvPolynomial.eval r p = mle A r - mle B r := by rw [map_mle]; simp [mle, mul_sub]
  have h0 : p ≠ 0 := fun e => bad (funext fun x => by
    have := ev fun i => if x i then 1 else 0
    rw [e, mle_cube, mle_cube, map_zero] at this; exact sub_eq_zero.1 this.symm)
  have hd : p.totalDegree ≤ m := by
    refine MvPolynomial.totalDegree_finsetSum_le fun x _ => (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, add_zero]
    refine (MvPolynomial.totalDegree_finsetProd _ _).trans ((sum_le_card_nsmul _ _ 1 fun i _ => ?_).trans (by simp))
    split
    · simp
    · exact (MvPolynomial.totalDegree_sub _ _).trans (by simp)
  have := MvPolynomial.schwartz_zippel_totalDegree h0 S
  rw [div_le_div_iff₀ (by positivity) hS] at this
  refine (Nat.mul_le_mul_right _ (card_le_card fun r h => ?_)).trans (le_trans (by exact_mod_cast this) (Nat.mul_le_mul_right _ hd))
  exact mem_filter.2 ⟨Fintype.mem_piFinset.2 (hs r h).1, by rw [ev, (hs r h).2, sub_self]⟩
/-- The multiset check on tuples: coins (gamma, delta_1..delta_d); different multisets of at most N tuples agree on at most an N/|S| share. -/
theorem multiset_vec_le {K : Type*} [CommRing K] [IsDomain K] {N d : ℕ} (A B : Multiset (K × (Fin d → K))) (hA : A.card ≤ N) (hB : B.card ≤ N)
    (bad : A ≠ B) (S : Finset K) (s : Finset (Fin (d + 1) → K)) (hs : ∀ c ∈ s, (∀ i, c i ∈ S) ∧
      (A.map fun k => c 0 + (k.1 + ∑ j, k.2 j * c j.succ)).prod = (B.map fun k => c 0 + (k.1 + ∑ j, k.2 j * c j.succ)).prod) :
    s.card * S.card ≤ N * S.card ^ (d + 1) := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp
  have hS : (0 : ℚ≥0) < S.card := by exact_mod_cast hS.card_pos
  let p (A : Multiset (K × (Fin d → K))) : MvPolynomial (Fin (d + 1)) K :=
    (A.map fun k => .X 0 + (.C k.1 + ∑ j, .C (k.2 j) * .X j.succ)).prod
  let e (k : K × (Fin d → K)) : MvPolynomial (Fin d) K := -(.C k.1 + ∑ j, .C (k.2 j) * .X j)
  have inj : Function.Injective e := fun k k' h => by
    have h0 : k.1 = k'.1 := by simpa [e] using congrArg (MvPolynomial.eval 0) h
    exact Prod.ext h0 (funext fun j => by simpa [e, h0, Pi.single_apply] using congrArg (MvPolynomial.eval (Pi.single j 1)) h)
  have rt (A) : (MvPolynomial.finSuccEquiv K d (p A)).roots = A.map e := by
    rw [← roots_multiset_prod_X_sub_C (A.map e), map_multiset_prod, Multiset.map_map, Multiset.map_map]
    refine congrArg roots (congrArg Multiset.prod (Multiset.map_congr rfl fun k _ => ?_))
    simp [e, MvPolynomial.finSuccEquiv_apply, -neg_add_rev]
  have h0 : p A - p B ≠ 0 := sub_ne_zero.2 fun h => bad (Multiset.map_injective inj (by rw [← rt, h, rt]))
  have dg (A) : (p A).totalDegree ≤ A.card := by
    refine (MvPolynomial.totalDegree_multiset_prod _).trans ((Multiset.sum_le_card_nsmul _ 1 fun x hx => ?_).trans (by simp))
    simp only [Multiset.map_map, Multiset.mem_map] at hx
    obtain ⟨k, -, rfl⟩ := hx
    exact (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp) ((MvPolynomial.totalDegree_add _ _).trans (max_le (by simp)
      (MvPolynomial.totalDegree_finsetSum_le fun j _ => (MvPolynomial.totalDegree_mul _ _).trans (by simp)))))
  have hd := (MvPolynomial.totalDegree_sub _ _).trans (max_le ((dg A).trans hA) ((dg B).trans hB))
  have := MvPolynomial.schwartz_zippel_totalDegree h0 S
  rw [div_le_div_iff₀ (by positivity) hS] at this
  refine (Nat.mul_le_mul_right _ (card_le_card fun r h => ?_)).trans (le_trans (by exact_mod_cast this) (Nat.mul_le_mul_right _ hd))
  refine mem_filter.2 ⟨Fintype.mem_piFinset.2 (hs r h).1, ?_⟩
  rw [map_sub, sub_eq_zero]
  simpa [p, map_multiset_prod] using (hs r h).2
/-- One random product checks N sent exponents: different vectors agree under powers of xi on at most N - 1 coins. -/
theorem powers_le {K : Type*} [CommRing K] [IsDomain K] {N : ℕ} (a b : Fin N → K) (bad : a ≠ b) (s : Finset K)
    (hs : ∀ ξ ∈ s, ∑ l, a l * ξ ^ (l : ℕ) = ∑ l, b l * ξ ^ (l : ℕ)) : s.card ≤ N - 1 := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 bad
  let p (a : Fin N → K) : K[X] := ∑ l, C (a l) * X ^ (l : ℕ)
  have d (a) : (p a).natDegree ≤ N - 1 :=
    natDegree_sum_le_of_forall_le _ _ fun j _ => (natDegree_C_mul_X_pow_le _ _).trans (by have := j.2; omega)
  have e (a) : (p a).coeff j = a j := by simp [p, coeff_X_pow, Fin.val_inj]
  exact round_le (coeff · j) (p b) (p a) (d b) (d a) (a j) (by rw [e]; exact hj.symm) (e a) s fun ξ h => by
    simpa [p, eval_finsetSum] using hs ξ h
theorem draws_le {F V O : Type*} [Field F] [Fintype V] [DecidableEq V] [AddCommGroup O] [Module F O] (m : V → O) (bad : m ≠ 0)
    (S : Finset F) (r : ℕ) (s : Finset (Fin r → V → F)) (hs : ∀ φ ∈ s, ∀ h, (∀ j, φ h j ∈ S) ∧ ∑ j, φ h j • m j = 0) :
    s.card * S.card ^ r ≤ (S.card ^ Fintype.card V) ^ r := by
  classical
  let Z := (Fintype.piFinset fun _ : V => S).filter fun φ => ∑ j, φ j • m j = 0
  have h1 := affine_le m 0 (.inl bad) S Z fun φ h => ⟨Fintype.mem_piFinset.1 (mem_filter.1 h).1, (mem_filter.1 h).2⟩
  have h2 : s.card ≤ Z.card ^ r := (card_le_card (t := Fintype.piFinset fun _ => Z) fun φ hφ => Fintype.mem_piFinset.2 fun h =>
    mem_filter.2 ⟨Fintype.mem_piFinset.2 (hs φ hφ h).1, (hs φ hφ h).2⟩).trans (by simp)
  exact (Nat.mul_le_mul_right _ h2).trans (by rw [← mul_pow]; exact Nat.pow_le_pow_left h1 r)
open Matrix in
/-- The fold: if MW + E differs from C over a field, M(W phi) + E phi = C phi holds in all r draws phi in S^V for at most a |S|^-r share
    (S = 40-bit entries, r = 3). -/
theorem fold_le {F I J V : Type*} [Field F] [Fintype J] [Fintype V] [DecidableEq V] (M : Matrix I J F) (W : Matrix J V F)
    (E C : Matrix I V F) (bad : M * W + E ≠ C) (S : Finset F) (r : ℕ) (s : Finset (Fin r → V → F))
    (hs : ∀ φ ∈ s, ∀ h, (∀ j, φ h j ∈ S) ∧ M *ᵥ (W *ᵥ φ h) + E *ᵥ φ h = C *ᵥ φ h) :
    s.card * S.card ^ r ≤ (S.card ^ Fintype.card V) ^ r :=
  draws_le (M * W + E - C)ᵀ (fun e => bad (sub_eq_zero.1 (transpose_eq_zero.1 e))) S r s fun φ hφ h => ⟨(hs φ hφ h).1, by
    rw [← vecMul_eq_sum, vecMul_transpose, sub_mulVec, add_mulVec, ← mulVec_mulVec, (hs φ hφ h).2, sub_self]⟩
/-- xi-test, soundness: false exponents E pass on at most h - 1 = n/2 - 1 coins xi < P (xi = +-1 and x = 0 cost nothing). -/
theorem xi_sound {n h c ζ : ℕ} (hn : 0 < n) (h5 : 5 ^ h ≡ 1 [MOD 2 * n]) (w : ℕ → ZMod P) (E : ℕ → ℕ) (l : ℕ) (hl : l < h)
    (bad : (E l : ZMod P) ≠ Est n c ζ w l) (s : Finset ℕ) (hs : ∀ ξ ∈ s, ξ < P ∧ XiPass n h c ζ w E ξ) : s.card ≤ h - 1 := by
  rw [← card_image_of_injOn (f := fun ξ : ℕ => (ξ : ZMod P)) fun a ha b hb e => by
    have := (ZMod.natCast_eq_natCast_iff' a b P).1 e
    rwa [Nat.mod_eq_of_lt (hs a ha).1, Nat.mod_eq_of_lt (hs b hb).1] at this]
  refine powers_le (fun l : Fin h => (E l : ZMod P)) (fun l => Est n c ζ w l) (fun e => bad (congrFun e ⟨l, hl⟩)) _ fun x hx => ?_
  obtain ⟨ξ, h', rfl⟩ := mem_image.1 hx
  rw [Fin.sum_univ_eq_sum_range fun l => (E l : ZMod P) * ξ ^ l, Fin.sum_univ_eq_sum_range fun l => Est n c ζ w l * ξ ^ l]
  exact xi_key hn (by omega) h5 (hs ξ h').1.le (hs ξ h').2
/-- xi-test, completeness: true exponents pass unless xi^h = 1 (two_values). -/
theorem xi_complete {n h c ζ : ℕ} (hn : 0 < n) (hh : 0 < h) (h5 : 5 ^ h ≡ 1 [MOD 2 * n]) (w : ℕ → ZMod P) (E : ℕ → ℕ)
    (ok : ∀ l < h, (E l : ZMod P) = Est n c ζ w l) (ξ : ℕ) (hξ : ξ ≤ P) (h1 : (ξ : ZMod P) ^ h ≠ 1) : XiPass n h c ζ w E ξ := by
  obtain ⟨u, hu⟩ : ∃ u : ZMod P, u * (1 - ξ ^ h) = 1 := ⟨_, inv_mul_cancel₀ (sub_ne_zero.2 h1.symm)⟩
  obtain ⟨τ, hτ⟩ : ∃ τ : ℕ → ZMod P, ∀ i, τ i = u * ∑ l ∈ range h, ξ ^ l * sx n ((ζ : ZMod P) ^ ·) (5 ^ l * i) := ⟨_, fun _ => rfl⟩
  have a (i) : sx n τ i = τ i := by
    rw [← Nat.mod_add_div i n, sx_add hn, sx_lt _ (Nat.mod_lt i hn), hτ, hτ, mul_left_comm, mul_sum _ _ ((-1) ^ _)]
    refine congrArg _ (sum_congr rfl fun l _ => ?_)
    rw [mul_add, mul_left_comm (5 ^ l), sx_add hn, pow_mul, Odd.neg_one_pow (Odd.pow (by decide))]; ring
  have b (i) : τ i = sx n ((ζ : ZMod P) ^ ·) i + ξ * τ (5 * i) := by
    obtain ⟨c, hc⟩ := (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by norm_num))).1 h5.symm
    have e : sx n ((ζ : ZMod P) ^ ·) (5 ^ h * i) = sx n ((ζ : ZMod P) ^ ·) i := by
      rw [show 5 ^ h * i = i + n * (2 * (c * i)) by
        rw [← Nat.sub_add_cancel (Nat.one_le_pow h 5 (by norm_num)), hc]; ring, sx_add hn, pow_mul]; simp
    have f := (sum_range_succ (fun l => (ξ : ZMod P) ^ l * sx n ((ζ : ZMod P) ^ ·) (5 ^ l * i)) h).symm.trans (sum_range_succ' _ h)
    simp only [e, pow_zero, one_mul, pow_succ' (ξ : ZMod P), pow_succ 5, mul_assoc, ← mul_sum] at f
    rw [hτ, hτ]; linear_combination u * f + sx n ((ζ : ZMod P) ^ ·) i * hu
  have d (j) : (sg n j (τ (j % n)).val : ZMod P) = τ j := by rw [sg_cast (ZMod.val_lt _).le, ← a j]; simp [sx]
  refine ⟨fun i => (τ i).val, fun i => ex (τ i), fun l => ex (u * ξ ^ l), fun i => (ZMod.val_lt _).le, fun _ _ => rfl, fun i hi => ?_,
    fun l _ => by rw [ex_pow, mul_assoc, ← pow_succ], ?_, ?_⟩ <;> beta_reduce
  · rw [ex_pow, ← ex_nat, ← ex_add, b i, sx_lt _ hi, sg_cast hξ, ← a (5 * i), Nat.cast_pow]
    congr 2; unfold sx; split <;> ring
  · rw [ex_pow, ← pow_one t, ← ex_nat, ← ex_add, mul_assoc, ← pow_succ, Nat.sub_add_cancel hh]
    congr 1; push_cast; linear_combination hu
  · simp only [ex_pow, ex_sum, d]
    rw [sum_congr rfl fun l hl => by rw [ok l (mem_range.1 hl)]]
    simp only [hτ, Est, mul_sum]
    rw [sum_comm]; exact congrArg _ (sum_congr rfl fun i _ => sum_congr rfl fun l _ => by ring)
/-- Ring switch, Frobenius form (the Moore matrix is regular): if sum_i D_i^(2^j) beta_i = 0 for all j < k, beta a basis of GF(2^k), then D = 0. -/
theorem moore {K : Type*} [Field K] [Algebra (ZMod 2) K] {k : ℕ} (β : Module.Basis (Fin k) (ZMod 2) K) (D : Fin k → K)
    (h : ∀ j < k, ∑ i, D i ^ 2 ^ j * β i = 0) : D = 0 := by
  classical
  have := Module.Finite.of_basis β
  have : Finite K := Module.finite_of_finite (ZMod 2)
  have := Fintype.ofFinite K
  have : CharP K 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) K).injective 2
  have hK : Fintype.card K = 2 ^ k := by rw [Module.card_fintype β]; simp
  have fr (x : K) : x ^ 2 ^ k = x := hK ▸ FiniteField.pow_card x
  let M : Matrix (Fin k) (Fin k) K := .of fun j i => β i ^ 2 ^ (j : ℕ)
  have det : M.det ≠ 0 := fun e => by
    obtain ⟨c, hc, e⟩ := Matrix.exists_vecMul_eq_zero_iff.2 e
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hc
    have : (∑ j, C (c j) * X ^ 2 ^ (j : ℕ) : K[X]) = 0 := by
      refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ Function.injective_id (fun x => ?_) (lt_of_le_of_lt
        (natDegree_sum_le_of_forall_le (n := 2 ^ k - 1) _ _ fun j _ => (natDegree_C_mul_X_pow_le _ _).trans
          (Nat.le_sub_one_of_lt (Nat.pow_lt_pow_right one_lt_two j.2))) (by rw [hK]; exact Nat.sub_lt (by positivity) one_pos))
      rw [id, ← β.sum_repr x]
      simp only [eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, sum_pow_char_pow, _root_.smul_pow, ZMod.pow_card_pow, mul_sum, mul_smul_comm]
      rw [sum_comm]
      exact sum_eq_zero fun i _ => by rw [← smul_sum, show ∑ j, c j * β i ^ 2 ^ (j : ℕ) = 0 from congrFun e i, smul_zero]
    have := congrArg (coeff · (2 ^ (j : ℕ))) this
    exact hj (by simpa [coeff_X_pow, Fin.val_inj] using this)
  refine Matrix.eq_zero_of_mulVec_eq_zero det (funext fun j => ?_)
  have := congrArg (· ^ 2 ^ (j : ℕ)) (h ((k - j) % k) (Nat.mod_lt _ j.pos))
  simp only [sum_pow_char_pow, mul_pow, ← pow_mul, ← pow_add, zero_pow (pow_ne_zero _ two_ne_zero)] at this
  rw [Pi.zero_apply, ← this, Matrix.mulVec, dotProduct]
  refine sum_congr rfl fun i _ => ?_
  by_cases z : (j : ℕ) = 0
  · simp [M, z, mul_comm]
  · rw [Nat.mod_eq_of_lt (by have := j.2; omega), Nat.sub_add_cancel j.2.le, fr, mul_comm]; rfl
/-- Core of the opening argument: gadgets (opened pair, emitted pairs) whose levels fall, that emit the true children of a true pair (CR), and whose
    opened list is roots + emitted list, open exactly the multiset O of true pairs (O = roots + children of O), each with its true children. -/
theorem gadget_multiset {N : Type*} [DecidableEq N] (lv : N → ℕ) (kids : N → Multiset N) (R O : Multiset N) (hk : ∀ o, ∀ c ∈ kids o, lv c < lv o)
    (hO : O = R + O.bind kids) (G : Multiset (N × Multiset N)) (fall : ∀ x ∈ G, ∀ c ∈ x.2, lv c < lv x.1)
    (cr : ∀ x ∈ G, x.1 ∈ O → x.2 = kids x.1) (eq : G.map (·.1) = R + G.bind (·.2)) : G.map (·.1) = O ∧ ∀ x ∈ G, x.2 = kids x.1 := by
  have cut {A : Type _} (S : Multiset A) (o : A → N) (ch : A → Multiset N) (h : ∀ x ∈ S, ∀ c ∈ ch x, lv c < lv (o x)) (l : ℕ) :
      (S.bind ch).filter (l ≤ lv ·) = ((S.filter fun x => l + 1 ≤ lv (o x)).bind ch).filter (l ≤ lv ·) := by
    nth_rewrite 1 [← Multiset.filter_add_not (fun x => l + 1 ≤ lv (o x)) S]
    rw [Multiset.add_bind, Multiset.filter_add, add_eq_left]
    refine Multiset.filter_eq_nil.2 fun c hc => ?_
    obtain ⟨x, hx, hc⟩ := Multiset.mem_bind.1 hc
    have := h x (Multiset.mem_filter.1 hx).1 c hc; have := (Multiset.mem_filter.1 hx).2; omega
  obtain ⟨L, hL⟩ : ∃ L, ∀ x ∈ O + G.map (·.1), lv x < L :=
    ⟨((O + G.map (·.1)).map lv).sup + 1, fun x hx => Nat.lt_succ_of_le (Multiset.le_sup (Multiset.mem_map_of_mem _ hx))⟩
  have key : (G.map (·.1)).filter (0 ≤ lv ·) = O.filter (0 ≤ lv ·) := by
    refine Nat.decreasingInduction (motive := fun l _ => (G.map (·.1)).filter (l ≤ lv ·) = O.filter (l ≤ lv ·)) (fun l _ ih => ?_) ?_ (Nat.zero_le L)
    · rw [eq, hO, Multiset.filter_add, Multiset.filter_add, cut G _ _ fall, cut O id kids (fun x _ => hk x)]
      simp only [id]
      rw [← ih, Multiset.filter_map, Multiset.bind_map]
      congr 2
      refine Multiset.bind_congr fun x hx => cr x (Multiset.mem_filter.1 hx).1 (Multiset.mem_of_mem_filter (p := (l + 1 ≤ lv ·)) ?_)
      rw [← ih]; exact Multiset.mem_filter.2 ⟨Multiset.mem_map_of_mem _ (Multiset.mem_filter.1 hx).1, (Multiset.mem_filter.1 hx).2⟩
    · rw [Multiset.filter_eq_nil.2 fun x hx => not_le.2 (hL x (by simp [hx])), Multiset.filter_eq_nil.2 fun x hx => not_le.2 (hL x (by simp [hx]))]
  simp only [zero_le, Multiset.filter_true] at key
  exact ⟨key, fun x hx => cr x hx (key ▸ Multiset.mem_map_of_mem _ hx)⟩
/-- trees of fixed depth whose absent subtrees are masked to 0 -/
inductive Tr (W : Type) : ℕ → Type
  | leaf (w : W) : Tr W 0
  | abs {n} : Tr W (n + 1)
  | node {n} (l r : Tr W n) : Tr W (n + 1)
def Tr.val {W : Type} [Zero W] (H : W × W → W) : {n : ℕ} → Tr W n → W
  | _, .leaf w => w | _, .abs => 0 | _, .node l r => H (l.val H, r.val H)
def Tr.calls {W : Type} [Zero W] (H : W × W → W) : {n : ℕ} → Tr W n → List (W × W)
  | _, .leaf _ => [] | _, .abs => [] | _, .node l r => (l.val H, r.val H) :: (l.calls H ++ r.calls H)
/-- Equal roots give equal trees (masks and leaves), or a collision or a preimage of 0 among the calls made. -/
theorem masked_tree_binds {W : Type} [Zero W] (H : W × W → W) : ∀ {n : ℕ} (a b : Tr W n), a.val H = b.val H →
    (∀ x ∈ a.calls H, ∀ y ∈ b.calls H, H x = H y → x = y) → (∀ x ∈ a.calls H ++ b.calls H, H x ≠ 0) → a = b
  | _, .leaf _, .leaf _, e, _, _ => congrArg _ e
  | _, .abs, .abs, _, _, _ => rfl
  | _, .abs, .node _ _, e, _, z => absurd e.symm (z _ (by simp [Tr.calls]))
  | _, .node _ _, .abs, e, _, z => absurd e (z _ (by simp [Tr.calls]))
  | _, .node l r, .node l' r', e, c, z => by
    have := Prod.ext_iff.1 (c _ (.head _) _ (.head _) e)
    simp only [Tr.calls, List.mem_append, List.mem_cons] at c z
    rw [masked_tree_binds H l l' this.1 (fun x h y h' => c x (by tauto) y (by tauto)) fun x h => z x (by rw [List.mem_append] at h; tauto),
      masked_tree_binds H r r' this.2 (fun x h y h' => c x (by tauto) y (by tauto)) fun x h => z x (by rw [List.mem_append] at h; tauto)]

/-! ## moved bytes and the carry automaton inside the link -/
/-- D is X's bits moved by u = u' + a mod 8(l + 1), complemented on an odd number of wraps (a = j rho). -/
theorem moved {l : ℕ} (X : Fin (l + 1) → BoxByteCode.Byte) (u : ℕ) (hu : u < 8 * (l + 1)) (a : ℕ) :
    BoxByteCode.bit (BoxByteCode.mulY^[a] X) ((u + a) % (8 * (l + 1))) = xor (BoxByteCode.bit X u) ((u + a) / (8 * (l + 1)) % 2 == 1) := by
  generalize hN : 8 * (l + 1) = N at *
  induction a with
  | zero => simp [Nat.mod_eq_of_lt hu, Nat.div_eq_of_lt hu]
  | succ a ih =>
    have h := BoxByteCode.bit_mulY (BoxByteCode.mulY^[a] X)
    have m := Nat.mod_lt (u + a) (show 0 < N by omega)
    have e := Nat.mod_add_div (u + a) N
    rw [hN] at h
    rw [Function.iterate_succ_apply', ← add_assoc]
    generalize (u + a) % N = x at *; generalize (u + a) / N = y at *
    rw [← e]
    by_cases c : x + 1 < N
    · rw [add_right_comm, Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ (by omega), Nat.mod_eq_of_lt c, Nat.div_eq_of_lt c, zero_add,
        h.2 x c, ih]
    · rw [show x + N * y + 1 = N * (y + 1) by rw [mul_add]; omega, Nat.mul_mod_right, Nat.mul_div_cancel_left _ (by omega), h.1,
        show N - 1 = x by omega, ih]
      rcases Nat.mod_two_eq_zero_or_one y with b | b <;> simp [Nat.add_mod, b]
/-- the carry automaton of width j + 1: weights w i a b z for bit i of r, u', u -/
def aut {R : Type*} [CommRing R] (j : ℕ) (w : ℕ → Bool → Bool → Bool → R) : ℕ → ℕ → R
  | 0, c => if c = 0 then 1 else 0
  | i + 1, c' => ∑ c ∈ range (j + 1), ∑ a : Bool, ∑ b : Bool,
      if (b.toNat + j * a.toNat + c) / 2 = c' then aut j w i c * w i a b ((b.toNat + j * a.toNat + c) % 2 == 1) else 0
theorem val_snoc {i : ℕ} (r : Fin i → Bool) (a : Bool) : val (Fin.snoc r a : Fin (i + 1) → Bool) = val r + 2 ^ i * a.toNat := by
  cases a <;> simp [val, Fin.sum_univ_castSucc]
theorem val_lt : ∀ {i : ℕ} (r : Fin i → Bool), val r < 2 ^ i
  | 0, r => by simp [val]
  | i + 1, r => by
    rw [← Fin.snoc_init_self r, val_snoc]; have := val_lt (Fin.init r); cases r (Fin.last i) <;> simp <;> omega
/-- State c after i bits is the sum of the weights of all (r, u', u) with u' + j r = u + 2^i c. -/
theorem aut_eq {R : Type*} [CommRing R] (j : ℕ) (w : ℕ → Bool → Bool → Bool → R) (i c : ℕ) : aut j w i c =
    ∑ r : Fin i → Bool, ∑ u : Fin i → Bool,
      if (val u + j * val r) / 2 ^ i = c then ∏ k : Fin i, w k (r k) (u k) ((val u + j * val r).testBit k) else 0 := by
  induction i generalizing c with
  | zero => simp [aut, val, @eq_comm _ c]
  | succ i ih =>
    have sp (F : (Fin (i + 1) → Bool) → R) : ∑ r, F r = ∑ a : Bool, ∑ r : Fin i → Bool, F (Fin.snoc r a) := by
      rw [← (Fin.snocEquiv fun _ => Bool).sum_comp, Fintype.sum_prod_type]; rfl
    simp only [aut, sp, ih, val_snoc, Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last]
    rw [sum_comm]; refine sum_congr rfl fun a _ => ?_
    rw [sum_comm, sum_comm (s := univ (α := Fin i → Bool))]; refine sum_congr rfl fun b _ => ?_
    simp only [← ite_zero_mul, ite_sum_zero]
    simp only [sum_mul]
    rw [sum_comm]; refine sum_congr rfl fun r _ => ?_
    rw [sum_comm]; refine sum_congr rfl fun u _ => ?_
    have lt : (val u + j * val r) / 2 ^ i < j + 1 := Nat.div_lt_of_lt_mul (by nlinarith [val_lt r, val_lt u])
    have e : val u + 2 ^ i * b.toNat + j * (val r + 2 ^ i * a.toNat) = 2 ^ i * (b.toNat + j * a.toNat) + (val u + j * val r) := by ring
    rw [sum_eq_single ((val u + j * val r) / 2 ^ i) (fun x _ h => by simp [h.symm]) (fun h => absurd (mem_range.2 lt) h), e, pow_succ,
      ← Nat.div_div_eq_div_mul, Nat.testBit_eq_decide_div_mod_eq, Nat.mul_add_div (by positivity)]
    simp only [ite_true]
    congr 2
    refine prod_congr rfl fun k _ => congrArg _ ?_
    simpa [Nat.testBit_mod_two_pow, -Nat.mul_add_mod_self_left] using
      congrArg (·.testBit k) (Nat.mul_add_mod (2 ^ i) (b.toNat + j * a.toNat) (val u + j * val r)).symm

/-! ## the link's sizes -/
/-- non-vacuity: the link's limbs fit (kappa 8 limbs x q, h 14 limbs x 2, 2^14 digit limbs and 2^20 rows against 7 limbs, masks x phi) -/
example : 2 ^ 64 * 2 ^ 53 + 2 ^ 112 * 2 + 2 ^ 14 * (2 ^ 8 * (2 ^ 11 * 2 ^ 56)) + 2 ^ 20 * (2 ^ 8 * 2 ^ 56) + 2 ^ 56 * (2 ^ 11 * 2 ^ 40) < P := by
  have := P_succ; omega
example (a : Fin (2 ^ 15) → ℤ[X]) (h : ∀ i, (a i).natDegree ≤ 2048) (h' : ∀ i, ∑ k ∈ (a i).support, |(a i).coeff k| ≤ 2 ^ 100) :
    Fits (w := fun _ => 8) (fun _ s => if s = 7 then -128 else 2 ^ (s : ℕ)) 2048 a 0 :=
  ⟨h, by simp, 0, by simp, by
    have := P_succ; simp only [show ∑ s : Fin 8, |if s = 7 then (-128 : ℤ) else 2 ^ (s : ℕ)| = 255 by decide]
    have := sum_le_card_nsmul univ _ _ fun i _ => mul_le_mul_of_nonneg_left (h' i) (show (0 : ℤ) ≤ 255 by norm_num)
    simp at this ⊢; omega⟩
example : 5 ^ 1024 ≡ 1 [MOD 2 * 2048] ∧ 5 ^ 2048 ≡ 1 [MOD 2 * 4096] := by decide +kernel
end LookupBox.Tie
