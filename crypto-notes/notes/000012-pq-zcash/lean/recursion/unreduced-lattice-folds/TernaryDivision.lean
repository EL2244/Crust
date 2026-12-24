import Mathlib
open Polynomial Finset

namespace TernaryDivision

/-- a nonzero ternary polynomial has leading coefficient ±1 -/
theorem ternary_unit (cb : ℤ[X]) (h0 : cb ≠ 0) (ht : ∀ i, |cb.coeff i| ≤ 1) :
    IsUnit cb.leadingCoeff := by
  have h1 : cb.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 h0
  have h2 : |cb.leadingCoeff| ≤ 1 := ht _
  rw [Int.isUnit_iff]; rw [abs_le] at h2; omega

/-- division with remainder over Z by such a cb exists -/
theorem exists_div (cb v : ℤ[X]) (hcb : IsUnit cb.leadingCoeff) :
    ∃ q r : ℤ[X], v = cb * q + r ∧ r.degree < cb.degree := by
  rcases Int.isUnit_iff.1 hcb with h | h
  · have hm : cb.Monic := h
    exact ⟨v /ₘ cb, v %ₘ cb, by rw [add_comm, modByMonic_add_div], degree_modByMonic_lt v hm⟩
  · have hm : (-cb).Monic := by simp [Monic, h]
    refine ⟨-(v /ₘ (-cb)), v %ₘ (-cb), ?_, by simpa using degree_modByMonic_lt v hm⟩
    have := modByMonic_add_div v (-cb)
    linear_combination -this

/-- Read in any domain S (F_p, an extension, Z or Q), the view v/cb is a polynomial
of degree < L iff the integer remainder and the quotient coefficients of degree ≥ L all vanish in S. -/
theorem reading_iff {S : Type*} [CommRing S] [IsDomain S] (cb v q r : ℤ[X])
    (hcb : IsUnit cb.leadingCoeff) (hv : v = cb * q + r) (hr : r.degree < cb.degree) (L : ℕ) :
    (∃ W : S[X], W.degree < L ∧ cb.map (Int.castRingHom S) * W = v.map (Int.castRingHom S)) ↔
      (∀ i, (r.coeff i : S) = 0) ∧ ∀ i, L ≤ i → (q.coeff i : S) = 0 := by
  set f := Int.castRingHom S
  have hlc : f cb.leadingCoeff ≠ 0 := (hcb.map f).ne_zero
  have hdeg : (cb.map f).degree = cb.degree := degree_map_eq_of_leadingCoeff_ne_zero f hlc
  have hne : cb.map f ≠ 0 := by
    intro h; apply hlc
    have : (cb.map f).coeff cb.natDegree = 0 := by rw [h]; rfl
    rwa [coeff_map] at this
  constructor
  · rintro ⟨W, hW, h⟩
    have h1 : r.map f = cb.map f * (W - q.map f) := by
      rw [hv, Polynomial.map_add, Polynomial.map_mul] at h; linear_combination -h
    have h2 : r.map f = 0 := eq_zero_of_dvd_of_degree_lt ⟨_, h1⟩
      (by rw [hdeg]; exact lt_of_le_of_lt degree_map_le hr)
    have h3 : W = q.map f := by
      rw [h2] at h1
      exact sub_eq_zero.1 ((mul_eq_zero.1 h1.symm).resolve_left hne)
    refine ⟨fun i => ?_, fun i hi => ?_⟩
    · have := congrArg (coeff · i) h2; simpa [f] using this
    · have := (degree_lt_iff_coeff_zero W L).1 hW i hi
      rw [h3] at this; simpa [f] using this
  · rintro ⟨h1, h2⟩
    refine ⟨q.map f, (degree_lt_iff_coeff_zero _ L).2 fun i hi => by simpa [f] using h2 i hi, ?_⟩
    have : r.map f = 0 := by ext i; simpa [f] using h1 i
    rw [hv, Polynomial.map_add, Polynomial.map_mul, this, add_zero]

/-- The polynomial is then the quotient q, read in S. -/
theorem reading_eq {S : Type*} [CommRing S] [IsDomain S] (cb v q r : ℤ[X])
    (hcb : IsUnit cb.leadingCoeff) (hv : v = cb * q + r) (hr : ∀ i, (r.coeff i : S) = 0) (W : S[X])
    (h : cb.map (Int.castRingHom S) * W = v.map (Int.castRingHom S)) : W = q.map (Int.castRingHom S) := by
  have hne : cb.map (Int.castRingHom S) ≠ 0 := fun e => (hcb.map (Int.castRingHom S)).ne_zero (by
    have : (cb.map (Int.castRingHom S)).coeff cb.natDegree = 0 := by rw [e]; rfl
    rwa [coeff_map] at this)
  have : r.map (Int.castRingHom S) = 0 := by ext i; simpa using hr i
  rw [hv, Polynomial.map_add, Polynomial.map_mul, this, add_zero] at h
  exact mul_left_cancel₀ hne h

/-- The bad-prime event: a nonzero integer of absolute value < 2^D has at most floor(D/b) prime factors ≥ 2^b
(indeed b * count < D). -/
theorem few_primes (n : ℤ) (hn : n ≠ 0) (D b : ℕ) (hD : n.natAbs < 2 ^ D) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ 2 ^ b ≤ p ∧ (p : ℤ) ∣ n) : b * P.card < D := by
  have h1 : ∏ p ∈ P, p ∣ n.natAbs :=
    Finset.prod_primes_dvd _ (fun p hp => (hP p hp).1.prime)
      (fun p hp => Int.natCast_dvd.1 (hP p hp).2.2)
  have h2 : (2 ^ b) ^ P.card ≤ ∏ p ∈ P, p := pow_card_le_prod _ _ _ fun p hp => (hP p hp).2.1
  have h3 := Nat.le_of_dvd (Int.natAbs_pos.2 hn) h1
  rw [← pow_mul] at h2
  exact (Nat.pow_lt_pow_iff_right (by norm_num)).1 (lt_of_le_of_lt (h2.trans h3) hD)

/-- Growth: dividing by a nonzero ternary cb, with a quotient of degree < n, at most
doubles the sup norm per step: remainder and quotient coefficients are ≤ 2^n β. -/
theorem growth (cb : ℤ[X]) (h0 : cb ≠ 0) (ht : ∀ i, |cb.coeff i| ≤ 1) (r : ℤ[X])
    (hr : r.degree < cb.degree) (n : ℕ) :
    ∀ (q : ℤ[X]) (β : ℤ), q.degree < n → (∀ i, |(cb * q + r).coeff i| ≤ β) →
      (∀ i, |r.coeff i| ≤ 2 ^ n * β) ∧ ∀ i, 2 * |q.coeff i| ≤ 2 ^ n * β := by
  induction n with
  | zero =>
    intro q β hq hv
    have : q = 0 := by simpa using hq
    subst this
    have hβ : 0 ≤ β := (abs_nonneg _).trans (hv 0)
    exact ⟨by simpa using hv, by simpa using hβ⟩
  | succ n ih =>
    intro q β hq hv
    have hβ : 0 ≤ β := (abs_nonneg _).trans (hv 0)
    set t := q.coeff n with htdef
    set q' := q - monomial n t with hq'
    have hq'c : ∀ i, q'.coeff i = if n = i then 0 else q.coeff i := by
      intro i; rw [hq', coeff_sub, coeff_monomial]; split_ifs with h
      · subst h; simp [htdef]
      · simp
    have hq'd : q'.degree < n := (degree_lt_iff_coeff_zero _ _).2 fun i hi => by
      rw [hq'c]; split_ifs with h
      · rfl
      · exact (degree_lt_iff_coeff_zero _ _).1 hq i (by omega)
    have hqn : q.natDegree ≤ n := by
      rw [natDegree_le_iff_coeff_eq_zero]
      exact fun i hi => (degree_lt_iff_coeff_zero _ _).1 hq i (by omega)
    have htop : (cb * q + r).coeff (cb.natDegree + n) = cb.leadingCoeff * t := by
      rw [coeff_add, coeff_mul_add_eq_of_natDegree_le le_rfl hqn]
      have : r.coeff (cb.natDegree + n) = 0 := by
        rw [degree_eq_natDegree h0] at hr
        exact (degree_lt_iff_coeff_zero _ _).1 hr _ (by omega)
      rw [this, add_zero]; rfl
    have htb : |t| ≤ β := by
      have := hv (cb.natDegree + n)
      rw [htop, abs_mul] at this
      rcases Int.isUnit_iff.1 (ternary_unit cb h0 ht) with h | h <;> simpa [h] using this
    have hv' : ∀ i, |(cb * q' + r).coeff i| ≤ 2 * β := by
      intro i
      have e : cb * q' + r = (cb * q + r) - C t * (cb * X ^ n) := by
        rw [hq', ← C_mul_X_pow_eq_monomial]; ring
      have hb : |(C t * (cb * X ^ n)).coeff i| ≤ β := by
        rw [coeff_C_mul, coeff_mul_X_pow', abs_mul]
        split_ifs
        · have := ht (i - n); nlinarith [abs_nonneg t, abs_nonneg (cb.coeff (i - n))]
        · simpa using hβ
      rw [e, coeff_sub]
      exact (abs_sub _ _).trans (by linarith [hv i])
    obtain ⟨h1, h2⟩ := ih q' (2 * β) hq'd hv'
    have e2 : (2 : ℤ) ^ (n + 1) * β = 2 ^ n * (2 * β) := by ring
    refine ⟨fun i => e2 ▸ h1 i, fun i => ?_⟩
    by_cases h : n = i
    · subst h
      have : (1 : ℤ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
      rw [e2]; nlinarith
    · have := h2 i; rw [hq'c, ite_eq_right h] at this; exact e2 ▸ this

/-- Bad primes of the division alone. cb nonzero ternary, deg v < n, |v|_inf < 2^e, and v/cb is NOT in
Z[X]_{<L}. Then the primes p ≥ 2^b at which v/cb reads as a polynomial of degree < L number < (n+e)/b. -/
theorem bad_primes (cb v : ℤ[X]) (h0 : cb ≠ 0) (ht : ∀ i, |cb.coeff i| ≤ 1) (n e L b : ℕ)
    (hvd : v.degree < n) (hv : ∀ i, |v.coeff i| < 2 ^ e)
    (hbad : ¬ ∃ W : ℤ[X], W.degree < L ∧ cb * W = v) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ 2 ^ b ≤ p ∧ ∃ W : (ZMod p)[X], W.degree < L ∧
      cb.map (Int.castRingHom (ZMod p)) * W = v.map (Int.castRingHom (ZMod p))) :
    b * P.card < n + e := by
  have hu := ternary_unit cb h0 ht
  obtain ⟨q, r, hqr, hr⟩ := exists_div cb v hu
  have hqd : q.degree < n := by
    by_cases hq : q = 0
    · simp [hq]
    · have h1 : r.degree < (cb * q).degree :=
        lt_of_lt_of_le hr (degree_le_mul_left cb hq)
      have h2 : v.degree = (cb * q).degree := by rw [hqr, degree_add_eq_left_of_degree_lt h1]
      have h3 : q.degree ≤ (cb * q).degree := by rw [mul_comm]; exact degree_le_mul_left q h0
      exact lt_of_le_of_lt (h2 ▸ h3) hvd
  obtain ⟨g1, g2⟩ := growth cb h0 ht r hr n q (2 ^ e - 1) hqd
    (fun i => by rw [← hqr]; have := hv i; omega)
  have hpos : (0 : ℤ) < 2 ^ n := by positivity
  have hlt : (2 : ℤ) ^ n * (2 ^ e - 1) < 2 ^ (n + e) := by rw [pow_add]; linarith
  have conv : ∀ m : ℤ, |m| < 2 ^ (n + e) → m.natAbs < 2 ^ (n + e) := by
    intro m hm; rw [Int.abs_eq_natAbs] at hm; exact_mod_cast hm
  have hZ := reading_iff (S := ℤ) cb v q r hu hqr hr L
  have hid : Int.castRingHom ℤ = RingHom.id ℤ := RingHom.ext_int _ _
  simp only [hid, Polynomial.map_id, Int.cast_id] at hZ
  have hp : ∀ p ∈ P, (∀ i, (p : ℤ) ∣ r.coeff i) ∧ ∀ i, L ≤ i → (p : ℤ) ∣ q.coeff i := by
    intro p hpP
    have : Fact p.Prime := ⟨(hP p hpP).1⟩
    have := (reading_iff (S := ZMod p) cb v q r hu hqr hr L).1 (hP p hpP).2.2
    simpa only [ZMod.intCast_zmod_eq_zero_iff_dvd] using this
  rw [hZ, not_and_or] at hbad
  rcases hbad with h | h
  · push Not at h
    obtain ⟨i, hi⟩ := h
    exact few_primes _ hi _ b (conv _ (lt_of_le_of_lt (g1 i) hlt)) P
      fun p hpP => ⟨(hP p hpP).1, (hP p hpP).2.1, (hp p hpP).1 i⟩
  · push Not at h
    obtain ⟨i, hL, hi⟩ := h
    refine few_primes _ hi _ b (conv _ ?_) P
      fun p hpP => ⟨(hP p hpP).1, (hP p hpP).2.1, (hp p hpP).2 i hL⟩
    have := g2 i; have := abs_nonneg (q.coeff i); linarith

/-- False readings: the true reading is N/Dn, the sent S is a polynomial with S ≠ N/Dn. Non-pole points of an
extension field where S = N/Dn number at most max(deg S + deg Dn, deg N). -/
theorem false_reading_points {K E : Type*} [Field K] [Field E] [Algebra K E] [DecidableEq E] (S N Dn : K[X])
    (hne : S * Dn ≠ N) (A : Finset E)
    (hA : ∀ x ∈ A, aeval x Dn ≠ 0 ∧ aeval x S = aeval x N / aeval x Dn) :
    A.card ≤ max (S.natDegree + Dn.natDegree) N.natDegree := by
  have h0 : (S * Dn - N).map (algebraMap K E) ≠ 0 :=
    Polynomial.map_ne_zero (sub_ne_zero.2 hne)
  calc A.card ≤ ((S * Dn - N).map (algebraMap K E)).roots.toFinset.card := by
        refine card_le_card fun x hx => ?_
        obtain ⟨h1, h2⟩ := hA x hx
        rw [Multiset.mem_toFinset, mem_roots h0, IsRoot, eval_map_algebraMap, map_sub, map_mul, h2]
        field_simp; ring
    _ ≤ _ := (Multiset.toFinset_card_le _).trans <| (card_roots' _).trans <|
        natDegree_map_le.trans <| (natDegree_sub_le _ _).trans
          (max_le_max natDegree_mul_le le_rfl)

/-- Equation defect: the defect of an integer equation of degree ≤ 2 on cells bounded by β is at most
(quadratic l1 mass) β^2 + (linear l1 mass) β + |constant|. -/
theorem defect_bound {ι : Type*} (s : Finset (ι × ι)) (t : Finset ι) (A : ι × ι → ℤ) (b w : ι → ℤ)
    (c β : ℤ) (hw : ∀ i, |w i| ≤ β) :
    |∑ p ∈ s, A p * (w p.1 * w p.2) + ∑ i ∈ t, b i * w i + c|
      ≤ (∑ p ∈ s, |A p|) * β ^ 2 + (∑ i ∈ t, |b i|) * β + |c| := by
  refine (abs_add_three _ _ _).trans ?_
  rw [sum_mul, sum_mul]
  gcongr
  · refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p _ => ?_)
    rw [abs_mul, abs_mul, sq]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (hw _) (hw _) (abs_nonneg _)
      ((abs_nonneg _).trans (hw p.1))) (abs_nonneg _)
  · refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hw _) (abs_nonneg _)

/-- value of a degree-2 integer equation on cells w in a ring S -/
def eqn {ι S : Type*} [CommRing S] (s : Finset (ι × ι)) (t : Finset ι) (A : ι × ι → ℤ) (b : ι → ℤ)
    (c : ℤ) (w : ι → S) : S :=
  ∑ p ∈ s, (A p : S) * (w p.1 * w p.2) + ∑ i ∈ t, (b i : S) * w i + c

/-- The bad primes for a full witness. Entry j has its own denominator cb j. The view (v_j/cb_j)_j is not
an integral witness (entries in Z[X]_{<L} whose coefficient cells (j,i) satisfy every equation k). Then the
primes p ≥ 2^b at which it reads as a witness mod p number < max(D, n+e)/b. -/
theorem bad_primes_witness {Jx κ : Type*} (cb v : Jx → ℤ[X]) (h0 : ∀ j, cb j ≠ 0)
    (ht : ∀ j i, |(cb j).coeff i| ≤ 1) (n e L b D m : ℕ) (hm : L + e ≤ m + 1) (hvd : ∀ j, (v j).degree < n) (hv : ∀ j i, |(v j).coeff i| < 2 ^ e)
    (s : κ → Finset ((Jx × ℕ) × (Jx × ℕ))) (t : κ → Finset (Jx × ℕ))
    (A : κ → (Jx × ℕ) × (Jx × ℕ) → ℤ) (B : κ → Jx × ℕ → ℤ) (c : κ → ℤ)
    (hD : ∀ k, (∑ p ∈ s k, |A k p|) * (2 ^ m) ^ 2 + (∑ i ∈ t k, |B k i|) * 2 ^ m + |c k|
      < 2 ^ D)
    (hbad : ¬ ∃ W : Jx → ℤ[X], (∀ j, (W j).degree < L ∧ cb j * W j = v j) ∧
      ∀ k, eqn (s k) (t k) (A k) (B k) (c k) (fun x => (W x.1).coeff x.2) = 0)
    (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ 2 ^ b ≤ p ∧ ∃ W : Jx → (ZMod p)[X], (∀ j, (W j).degree < L ∧
      (cb j).map (Int.castRingHom (ZMod p)) * W j = (v j).map (Int.castRingHom (ZMod p))) ∧
      ∀ k, eqn (s k) (t k) (A k) (B k) (c k) (fun x => (W x.1).coeff x.2) = 0) :
    b * P.card < max D (n + e) := by
  by_cases hint : ∀ j, ∃ W : ℤ[X], W.degree < L ∧ cb j * W = v j
  · choose W hW using hint
    obtain ⟨k, hk⟩ : ∃ k, eqn (s k) (t k) (A k) (B k) (c k) (fun x => (W x.1).coeff x.2) ≠ 0 := by
      by_contra h; push Not at h; exact hbad ⟨W, hW, h⟩
    have hw : ∀ x : Jx × ℕ, |(W x.1).coeff x.2| ≤ 2 ^ m := by
      intro x
      have := (growth _ (h0 x.1) (ht x.1) 0 (by rw [degree_zero]; exact bot_lt_iff_ne_bot.2 (degree_ne_bot.2 (h0 _))) L
        (W x.1) (2 ^ e) (hW x.1).1 (fun i => by rw [add_zero, (hW x.1).2]; exact (hv _ i).le)).2 x.2
      have h2 : (2 : ℤ) ^ (L + e) ≤ 2 ^ (m + 1) := pow_le_pow_right₀ (by norm_num) hm
      rw [pow_add, pow_succ] at h2; linarith
    have hb := (defect_bound (s k) (t k) (A k) (B k) _ (c k) _ hw).trans_lt (hD k)
    refine lt_max_of_lt_left (few_primes _ hk D b ?_ P fun p hp => ⟨(hP p hp).1, (hP p hp).2.1, ?_⟩)
    · rw [Int.abs_eq_natAbs] at hb
      simp only [eqn, Int.cast_id]
      exact_mod_cast hb
    · have : Fact p.Prime := ⟨(hP p hp).1⟩
      obtain ⟨Wp, h1, h2⟩ := (hP p hp).2.2
      have hne : ∀ j, (cb j).map (Int.castRingHom (ZMod p)) ≠ 0 := by
        intro j h
        apply ((ternary_unit _ (h0 j) (ht j)).map (Int.castRingHom (ZMod p))).ne_zero
        have : ((cb j).map (Int.castRingHom (ZMod p))).coeff (cb j).natDegree = 0 := by rw [h]; rfl
        rwa [coeff_map] at this
      have e1 : ∀ j, Wp j = (W j).map (Int.castRingHom (ZMod p)) := fun j =>
        mul_left_cancel₀ (hne j) (by rw [(h1 j).2, ← Polynomial.map_mul, (hW j).2])
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← h2 k]
      simp [eqn, e1]
  · push Not at hint
    obtain ⟨j, hj⟩ := hint
    refine lt_max_of_lt_right (bad_primes (cb j) (v j) (h0 j) (ht j) n e L b (hvd j) (hv j)
      (fun ⟨W, h1, h2⟩ => hj W h1 h2) P fun p hp => ⟨(hP p hp).1, (hP p hp).2.1, ?_⟩)
    obtain ⟨Wp, h1, -⟩ := (hP p hp).2.2
    exact ⟨Wp j, h1 j⟩

/-- Lemma D.3, step 1, at the parameters of section D: certificates of degree below 372 with coefficients below
2^24, L = 232, and equations within the bound 2^1042 of the relation. At most 6 primes above 2^149 are bad. -/
theorem six_primes {Jx κ : Type*} (cb v : Jx → ℤ[X]) (h0 : ∀ j, cb j ≠ 0)
    (ht : ∀ j i, |(cb j).coeff i| ≤ 1) (hvd : ∀ j, (v j).degree < (372 : ℕ))
    (hv : ∀ j i, |(v j).coeff i| < 2 ^ 24) (t : κ → Finset (Jx × ℕ)) (a b : κ → Jx × ℕ → ℤ) (g : κ → ℤ)
    (hD : ∀ k, 2 ^ 510 * ∑ u ∈ t k, |a k u| + 2 ^ 255 * ∑ u ∈ t k, |b k u| + |g k| < 2 ^ 1042)
    (hbad : ¬ ∃ W : Jx → ℤ[X], (∀ j, (W j).degree < (232 : ℕ) ∧ cb j * W j = v j) ∧
      ∀ k, ∑ u ∈ t k, (a k u * (W u.1).coeff u.2 ^ 2 + b k u * (W u.1).coeff u.2) = g k)
    (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ 2 ^ 149 ≤ p ∧ ∃ W : Jx → (ZMod p)[X], (∀ j, (W j).degree < (232 : ℕ) ∧
      (cb j).map (Int.castRingHom (ZMod p)) * W j = (v j).map (Int.castRingHom (ZMod p))) ∧
      ∀ k, ∑ u ∈ t k, ((a k u : ZMod p) * (W u.1).coeff u.2 ^ 2 + b k u * (W u.1).coeff u.2) = g k) :
    P.card ≤ 6 := by
  classical
  let δ : Jx × ℕ ↪ (Jx × ℕ) × (Jx × ℕ) := ⟨fun u => (u, u), fun _ _ h => congrArg Prod.fst h⟩
  have hδ : ∀ u, δ u = (u, u) := fun _ => rfl
  have e : ∀ {S : Type} [CommRing S] k (w : Jx × ℕ → S),
      eqn ((t k).map δ) (t k) (fun p => a k p.1) (b k) (-g k) w = 0 ↔
        ∑ u ∈ t k, ((a k u : S) * w u ^ 2 + b k u * w u) = g k := fun k w => by
    simp [eqn, hδ, sum_add_distrib, sq, add_neg_eq_zero]
  have := bad_primes_witness cb v h0 ht 372 24 232 149 1042 255 (by norm_num) hvd hv
    (fun k => (t k).map δ) t (fun k p => a k p.1) b (fun k => -g k)
    (fun k => by
      have := hD k
      simp only [sum_map, hδ, abs_neg, ← pow_mul]
      rwa [show 255 * 2 = 510 from rfl, mul_comm, mul_comm (∑ i ∈ t k, |b k i|)])
    (by simpa only [e, Int.cast_id] using hbad) P (by simpa only [e] using hP)
  omega

/-- Non-vacuity of the equation check: the cell 3 fails w^2 - w - 1 = 0 over Z and passes mod 5. -/
example : eqn ({((), ())} : Finset (Unit × Unit)) {()} (fun _ => 1) (fun _ => -1) (-1) (fun _ => (3 : ℤ)) ≠ 0 ∧
    eqn ({((), ())} : Finset (Unit × Unit)) {()} (fun _ => 1) (fun _ => -1) (-1) (fun _ => (3 : ZMod 5)) = 0 := by
  decide

/-- Non-vacuity: cb = X, v = 5 is not integral, yet reads as 0 at the prime 5. -/
example : (¬ ∃ W : ℤ[X], W.degree < (3 : ℕ) ∧ X * W = C 5) ∧
    ∃ W : (ZMod 5)[X], W.degree < (3 : ℕ) ∧
      (X : ℤ[X]).map (Int.castRingHom (ZMod 5)) * W = (C 5 : ℤ[X]).map (Int.castRingHom (ZMod 5)) := by
  constructor
  · rintro ⟨W, -, h⟩
    have := congrArg (coeff · 0) h
    simp at this
  · refine ⟨0, by rw [degree_zero]; exact WithBot.bot_lt_coe _, ?_⟩
    have : (Int.castRingHom (ZMod 5)) 5 = 0 := by decide
    rw [map_C, this]; simp

end TernaryDivision
#print axioms TernaryDivision.reading_iff
#print axioms TernaryDivision.few_primes
#print axioms TernaryDivision.six_primes
#print axioms TernaryDivision.growth
#print axioms TernaryDivision.bad_primes
#print axioms TernaryDivision.bad_primes_witness
#print axioms TernaryDivision.false_reading_points
#print axioms TernaryDivision.defect_bound
#print axioms TernaryDivision.exists_div
#print axioms TernaryDivision.ternary_unit
#print axioms TernaryDivision.reading_eq
