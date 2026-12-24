import Mathlib
open Polynomial Finset LaurentPolynomial

namespace LaurentIntegrality
abbrev Lz := LaurentPolynomial ℤ

/-- evaluation of an integer Laurent polynomial at a nonzero complex number -/
noncomputable def ev (z : ℂˣ) : Lz →+* ℂ := LaurentPolynomial.eval₂ (Int.castRingHom ℂ) z

lemma ev_invert (z : ℂˣ) (hz : ‖(z : ℂ)‖ = 1) (p : Lz) :
    ev z (invert p) = (starRingEnd ℂ) (ev z p) := by
  have hc : (starRingEnd ℂ) (z : ℂ) = (z : ℂ)⁻¹ := (Complex.inv_eq_conj hz).symm
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq => simp [map_add, hp, hq]
  | C_mul_T n a =>
    simp [ev, map_mul, hc]

lemma ev_toLaurent (z : ℂˣ) (f : ℤ[X]) : ev z (toLaurent f) = aeval (z : ℂ) f := by
  simp [ev, LaurentPolynomial.eval₂_toLaurent, aeval_def]

lemma poly_dvd (m : ℤ[X]) (hm : Irreducible m) (z : ℂ) (hz : aeval z m = 0)
    (f : ℤ[X]) (hf : aeval z f = 0) : m ∣ f := by
  have hdeg : m.natDegree ≠ 0 := by
    intro h
    rw [eq_C_of_natDegree_eq_zero h] at hz
    have : m.coeff 0 = 0 := by simpa using hz
    apply hm.ne_zero
    rw [eq_C_of_natDegree_eq_zero h, this, map_zero]
  have hprim := hm.isPrimitive hdeg
  have hq : Irreducible (m.map (Int.castRingHom ℚ)) :=
    (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hprim).1 hm
  have hz' : aeval z (m.map (Int.castRingHom ℚ)) = 0 := by
    rw [← hz]; exact aeval_map_algebraMap ℚ z m
  have hf' : aeval z (f.map (Int.castRingHom ℚ)) = 0 := by
    rw [← hf]; exact aeval_map_algebraMap ℚ z f
  have h1 := minpoly.dvd ℚ z hz'
  have h2 := minpoly.dvd ℚ z hf'
  have h3 : m.map (Int.castRingHom ℚ) ∣ minpoly ℚ z := by
    rcases hq.dvd_iff.1 h1 with h | h
    · exact absurd h (minpoly.not_isUnit ℚ z)
    · exact h.dvd
  exact (IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast m f hprim).2 (h3.trans h2)

lemma laurent_dvd (m : ℤ[X]) (hm : Irreducible m) (z : ℂˣ) (hz : aeval (z : ℂ) m = 0)
    (a : Lz) (ha : ev z a = 0) : toLaurent m ∣ a := by
  obtain ⟨n, f, hf⟩ := LaurentPolynomial.exists_T_pow a
  have h0 : aeval (z : ℂ) f = 0 := by rw [← ev_toLaurent, hf, map_mul, ha, zero_mul]
  have := map_dvd toLaurent (poly_dvd m hm z hz f h0)
  rw [hf] at this
  exact (isUnit_T (n : ℤ)).dvd_mul_right.1 this

/-- the form sum_g om_g (2 x* x - J* x - x* J) at x_g = a_g/d, multiplied by d d* (* is X -> 1/X).
`form s om x J 1` is the form itself. -/
noncomputable def form {G : Type*} (s : Finset G) (om : G → ℤ) (a J : G → Lz) (d : Lz) : Lz :=
  ∑ g ∈ s, (om g : Lz) * (2 * invert (a g) * a g - invert (J g) * a g * invert d
      - invert (a g) * J g * d)

/-- Positivity step: if the form at x_g = a_g/d is a Laurent polynomial Φ, every root of d on the
unit circle is a root of every a_g. J arbitrary. -/
theorem positivity_step {G : Type*} (s : Finset G) (om : G → ℤ) (hom : ∀ g ∈ s, 0 < om g)
    (a J : G → Lz) (d Φ : Lz) (h : form s om a J d = Φ * (d * invert d))
    (z : ℂˣ) (hz : ‖(z : ℂ)‖ = 1) (hd : ev z d = 0) : ∀ g ∈ s, ev z (a g) = 0 := by
  have h1 := congrArg (ev z) h
  have h2 : ev z 2 = 2 := map_ofNat _ 2
  simp only [form, map_sum, map_mul, map_sub, ev_invert z hz, hd, map_zero, mul_zero, sub_zero,
    map_intCast, h2] at h1
  have h3 : ∑ g ∈ s, (om g : ℝ) * (2 * Complex.normSq (ev z (a g))) = 0 := by
    have : ((∑ g ∈ s, (om g : ℝ) * (2 * Complex.normSq (ev z (a g))) : ℝ) : ℂ) = 0 := by
      rw [← h1]; push_cast
      refine sum_congr rfl fun g _ => ?_
      rw [Complex.normSq_eq_conj_mul_self]; ring
    exact_mod_cast this
  intro g hg
  have hpos : ∀ g ∈ s, (0 : ℝ) < om g := fun g hg => by exact_mod_cast hom g hg
  have := (sum_eq_zero_iff_of_nonneg (fun g hg => mul_nonneg (hpos g hg).le
    (mul_nonneg (by norm_num) (Complex.normSq_nonneg _)))).1 h3 g hg
  have h4 := (mul_eq_zero.1 this).resolve_left (hpos g hg).ne'
  exact Complex.normSq_eq_zero.1 (by linarith)

/-- Integrality: the common denominator d is any product, with
repetition, of irreducible integer polynomials each having a root on the unit circle (cyclotomic, Salem,
also non-monic); powers of X are units. If the form at a_g/d is an INTEGER Laurent polynomial (rational: laurent_integrality_rat), every a_g/d lies in
Z[X,1/X]. -/
theorem laurent_integrality {G : Type*} (s : Finset G) (om : G → ℤ) (hom : ∀ g ∈ s, 0 < om g)
    (J : G → Lz) (Φ : Lz) (ms : List ℤ[X])
    (hms : ∀ m ∈ ms, Irreducible m ∧ ∃ z : ℂ, ‖z‖ = 1 ∧ aeval z m = 0)
    (a : G → Lz)
    (h : form s om a J (toLaurent ms.prod) = Φ * (toLaurent ms.prod * invert (toLaurent ms.prod))) :
    ∃ x : G → Lz, (∀ g ∈ s, a g = toLaurent ms.prod * x g) ∧ form s om x J 1 = Φ := by
  classical
  induction ms generalizing a with
  | nil => exact ⟨a, by simp, by simpa using h⟩
  | cons m ms ih =>
    obtain ⟨hm, z, hz, hz0⟩ := hms m (by simp)
    have hzne : z ≠ 0 := by rintro rfl; simp at hz
    have hd : ev (Units.mk0 z hzne) (toLaurent (m :: ms).prod) = 0 := by
      rw [ev_toLaurent]; simp [hz0]
    have h0 := positivity_step s om hom a J _ Φ h (Units.mk0 z hzne) hz hd
    have hdv : ∀ g, ∃ b, g ∈ s → a g = toLaurent m * b := by
      intro g
      by_cases hg : g ∈ s
      · obtain ⟨b, hb⟩ := laurent_dvd m hm (Units.mk0 z hzne) hz0 (a g) (h0 g hg)
        exact ⟨b, fun _ => hb⟩
      · exact ⟨0, fun h => absurd h hg⟩
    choose b hb using hdv
    have hmne : (toLaurent m : Lz) ≠ 0 := by
      simpa [toLaurent_ne_zero] using hm.ne_zero
    have hmne' : invert (toLaurent m : Lz) ≠ 0 := by
      simpa using hmne
    have key : form s om b J (toLaurent ms.prod)
        = Φ * (toLaurent ms.prod * invert (toLaurent ms.prod)) := by
      apply mul_left_cancel₀ (mul_ne_zero hmne hmne')
      have e : form s om a J (toLaurent (m :: ms).prod)
          = toLaurent m * invert (toLaurent m) * form s om b J (toLaurent ms.prod) := by
        unfold form
        rw [mul_sum]
        refine sum_congr rfl fun g hg => ?_
        rw [hb g hg]; simp only [List.prod_cons, map_mul]; ring
      rw [← e, h]; simp only [List.prod_cons, map_mul]; ring
    obtain ⟨x, hx, hΦ⟩ := ih (fun m' hm' => hms m' (by simp [hm'])) b key
    refine ⟨x, fun g hg => ?_, hΦ⟩
    rw [hb g hg, hx g hg]; simp only [List.prod_cons, map_mul]; ring

/-- laurent_integrality stated in the fraction field K = Q(X): x_g = a_g/d, x_g* = a_g*/d*. -/
theorem laurent_integrality_frac {K : Type*} [Field K] [Algebra Lz K] [IsFractionRing Lz K]
    {G : Type*} (s : Finset G) (om : G → ℤ) (hom : ∀ g ∈ s, 0 < om g)
    (J : G → Lz) (Φ : Lz) (ms : List ℤ[X])
    (hms : ∀ m ∈ ms, Irreducible m ∧ ∃ z : ℂ, ‖z‖ = 1 ∧ aeval z m = 0)
    (a : G → Lz) (x xs : G → K)
    (hx : ∀ g, x g = algebraMap Lz K (a g) / algebraMap Lz K (toLaurent ms.prod))
    (hxs : ∀ g, xs g = algebraMap Lz K (invert (a g)) / algebraMap Lz K (invert (toLaurent ms.prod)))
    (h : ∑ g ∈ s, (om g : K) * (2 * xs g * x g - algebraMap Lz K (invert (J g)) * x g
      - xs g * algebraMap Lz K (J g)) = algebraMap Lz K Φ) :
    ∀ g ∈ s, ∃ y : Lz, x g = algebraMap Lz K y := by
  have inj := IsFractionRing.injective Lz K
  have hp : ms.prod ≠ 0 := List.prod_ne_zero fun h0 => (hms 0 h0).1.ne_zero rfl
  have hd : (toLaurent ms.prod : Lz) ≠ 0 := toLaurent_ne_zero.2 hp
  have hd' : invert (toLaurent ms.prod : Lz) ≠ 0 := by simpa using hd
  have h1 := (map_ne_zero_iff _ inj).2 hd
  have h2 := (map_ne_zero_iff _ inj).2 hd'
  obtain ⟨y, hy, -⟩ := laurent_integrality s om hom J Φ ms hms a (by
    apply inj
    rw [map_mul, ← h, sum_mul, form, map_sum]
    refine sum_congr rfl fun g _ => ?_
    simp only [map_mul, map_sub, map_intCast, map_ofNat, hx, hxs]
    field_simp)
  exact fun g hg => ⟨y g, by rw [hx, hy g hg, map_mul]; field_simp⟩

/-- Integrality with the form in Q[X,1/X] (a finite sum of q_n X^n, q_n rational): every
x_g = a_g/d lies in Z[X,1/X]. -/
theorem laurent_integrality_rat {K : Type*} [Field K] [CharZero K] [Algebra Lz K] [IsFractionRing Lz K]
    {G : Type*} (s : Finset G) (om : G → ℤ) (hom : ∀ g ∈ s, 0 < om g)
    (J : G → Lz) (t : Finset ℤ) (q : ℤ → ℚ) (ms : List ℤ[X])
    (hms : ∀ m ∈ ms, Irreducible m ∧ ∃ z : ℂ, ‖z‖ = 1 ∧ aeval z m = 0)
    (a : G → Lz) (x xs : G → K)
    (hx : ∀ g, x g = algebraMap Lz K (a g) / algebraMap Lz K (toLaurent ms.prod))
    (hxs : ∀ g, xs g = algebraMap Lz K (invert (a g)) / algebraMap Lz K (invert (toLaurent ms.prod)))
    (h : ∑ g ∈ s, (om g : K) * (2 * xs g * x g - algebraMap Lz K (invert (J g)) * x g
      - xs g * algebraMap Lz K (J g)) = ∑ n ∈ t, (q n : K) * algebraMap Lz K (T n)) :
    ∀ g ∈ s, ∃ y : Lz, x g = algebraMap Lz K y := by
  have key : ∃ (nb : ℤ) (Φ : Lz), 0 < nb ∧
      (nb : K) * ∑ n ∈ t, (q n : K) * algebraMap Lz K (T n) = algebraMap Lz K Φ := by
    clear h
    induction t using Finset.induction_on with
    | empty => exact ⟨1, 0, one_pos, by simp⟩
    | insert n t hn ih =>
      obtain ⟨nb, Φ, h0, h1⟩ := ih
      refine ⟨nb * (q n).den, (nb : Lz) * ((q n).num : Lz) * T n + ((q n).den : Lz) * Φ,
        mul_pos h0 (by exact_mod_cast (q n).den_pos), ?_⟩
      have hd : ((q n).den : K) * (q n : K) = ((q n).num : K) := by
        exact_mod_cast Rat.den_mul_eq_num (q n)
      rw [sum_insert hn]
      simp only [map_add, map_mul, map_intCast, map_natCast, ← h1, ← hd]
      push_cast; ring
  obtain ⟨nb, Φ, h0, h1⟩ := key
  refine laurent_integrality_frac s (fun g => nb * om g) (fun g hg => mul_pos h0 (hom g hg)) J Φ ms hms a x xs
    hx hxs ?_
  rw [← h1, ← h, mul_sum]
  exact sum_congr rfl fun g _ => by push_cast; ring

/-- Lemma B.1(a): every monic multiple of g has l2 norm ≥ M(g). -/
theorem landau_step (p g : ℂ[X]) (hp : p.Monic) :
    g.mahlerMeasure ≤ √(∑ i ∈ (p * g).support, ‖(p * g).coeff i‖ ^ 2) := by
  refine le_trans ?_ (mahlerMeasure_le_sqrt_sum_sq_norm_coeff (p * g))
  rw [mahlerMeasure_mul]
  exact le_mul_of_one_le_left (mahlerMeasure_nonneg g)
    (one_le_mahlerMeasure_of_one_le_norm_leadingCoeff (by simp [hp.leadingCoeff]))

lemma ct_pair (x y : Lz) :
    (invert x * y).coeff 0 = ∑ n ∈ y.coeff.support, x.coeff n * y.coeff n := by
  rw [AddMonoidAlgebra.coeff_mul_apply_right]
  simp [Finsupp.sum]

lemma ct_symm (x y : Lz) : (invert x * y).coeff 0 = (invert y * x).coeff 0 := by
  have h : invert y * x = invert (invert x * y) := by
    rw [map_mul, involutive_invert x, mul_comm]
  rw [h, invert_apply, neg_zero]

/-- The constant term of form s om x J 1 is 2 sum_g om_g sum_n x_{g,n} (x_{g,n} - J_{g,n}). -/
theorem ct_form {G : Type*} (s : Finset G) (om : G → ℤ) (x J : G → Lz) :
    (form s om x J 1).coeff 0 = ∑ g ∈ s, ∑ n ∈ (x g).coeff.support,
      2 * om g * ((x g).coeff n * ((x g).coeff n - (J g).coeff n)) := by
  unfold form
  rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  refine sum_congr rfl fun g _ => ?_
  have e : (om g : Lz) * (2 * invert (x g) * x g - invert (J g) * x g * invert 1
      - invert (x g) * J g * 1) = om g • (invert (x g) * x g + invert (x g) * x g
        - invert (J g) * x g - invert (x g) * J g) := by
    rw [map_one, zsmul_eq_mul]; ring
  rw [e]
  simp only [AddMonoidAlgebra.coeff_smul, AddMonoidAlgebra.coeff_sub, AddMonoidAlgebra.coeff_add,
    Finsupp.smul_apply, Finsupp.sub_apply, Finsupp.add_apply, smul_eq_mul]
  rw [ct_symm (x g) (J g), ct_pair, ct_pair, ← sum_add_distrib, ← sum_sub_distrib,
    ← sum_sub_distrib, mul_sum]
  exact sum_congr rfl fun n _ => by ring

lemma cell_nonneg (u j : ℤ) (hj : j = 0 ∨ j = 1) : 0 ≤ u * (u - j) := by
  rcases hj with rfl | rfl
  · nlinarith [sq_nonneg u]
  · rcases le_or_gt u 0 with h | h <;> nlinarith

/-- constant-term lemma: for integral x, 0/1 indicators J and positive weights the constant term is
≥ 0, and is 0 iff every coefficient of x_g (at every position) is 0 or that of J_g. -/
theorem ct_lemma {G : Type*} (s : Finset G) (om : G → ℤ) (hom : ∀ g ∈ s, 0 < om g) (x J : G → Lz)
    (hJ : ∀ g ∈ s, ∀ n, (J g).coeff n = 0 ∨ (J g).coeff n = 1) :
    0 ≤ (form s om x J 1).coeff 0 ∧ ((form s om x J 1).coeff 0 = 0 ↔
      ∀ g ∈ s, ∀ n, (x g).coeff n = 0 ∨ (x g).coeff n = (J g).coeff n) := by
  rw [ct_form]
  have nn : ∀ g ∈ s, ∀ n ∈ (x g).coeff.support,
      0 ≤ 2 * om g * ((x g).coeff n * ((x g).coeff n - (J g).coeff n)) := fun g hg n _ =>
    mul_nonneg (by have := hom g hg; omega) (cell_nonneg _ _ (hJ g hg n))
  refine ⟨sum_nonneg fun g hg => sum_nonneg (nn g hg), ?_⟩
  rw [sum_eq_zero_iff_of_nonneg fun g hg => sum_nonneg (nn g hg)]
  refine forall₂_congr fun g hg => ?_
  rw [sum_eq_zero_iff_of_nonneg (nn g hg)]
  refine forall_congr' fun n => ?_
  have := (hom g hg).ne'
  by_cases h0 : (x g).coeff n = 0
  · simp [h0]
  · simp [h0, this, sub_eq_zero]

lemma ct_Xe (v : ℤ[X]) : (toLaurent (X * v) : Lz).coeff 0 = 0 := by
  by_contra h
  have h1 : (0 : ℤ) ∈ (toLaurent (X * v) : Lz).coeff.support := Finsupp.mem_support_iff.2 h
  rw [support_coeff_toLaurent, mem_map] at h1
  obtain ⟨n, hn, h2⟩ := h1
  have : n = 0 := by simpa using h2
  subst this
  simp at hn

/-- Vanishing form gives integral bits. Views x_g = a_g/d with d as in laurent_integrality, garbage
E = v/nb in Q[X] (nb any nonzero integer), offset D with ct D = 0, and the c c* coefficient
Φ + X E + (X E)* + D vanishes (cleared by nb d d*). Then every x_g is an integer Laurent polynomial whose
coefficients are 0 or those of J_g. -/
theorem form_vanishing_integral_bits {G : Type*} (s : Finset G) (om : G → ℤ) (hom : ∀ g ∈ s, 0 < om g)
    (J : G → Lz) (hJ : ∀ g ∈ s, ∀ n, (J g).coeff n = 0 ∨ (J g).coeff n = 1) (ms : List ℤ[X])
    (hms : ∀ m ∈ ms, Irreducible m ∧ ∃ z : ℂ, ‖z‖ = 1 ∧ aeval z m = 0)
    (a : G → Lz) (nb : ℤ) (hnb : nb ≠ 0) (v : ℤ[X]) (D : Lz) (hD : D.coeff 0 = 0)
    (h : (nb : Lz) * form s om a J (toLaurent ms.prod) +
      (toLaurent (X * v) + invert (toLaurent (X * v)) + (nb : Lz) * D) *
        (toLaurent ms.prod * invert (toLaurent ms.prod)) = 0) :
    ∃ x : G → Lz, ∀ g ∈ s, a g = toLaurent ms.prod * x g ∧
      ∀ n, (x g).coeff n = 0 ∨ (x g).coeff n = (J g).coeff n := by
  have hom' : ∀ g ∈ s, 0 < nb ^ 2 * om g := fun g hg => mul_pos (by positivity) (hom g hg)
  have e : form s (fun g => nb ^ 2 * om g) a J (toLaurent ms.prod)
      = (nb : Lz) ^ 2 * form s om a J (toLaurent ms.prod) := by
    unfold form; rw [mul_sum]; exact sum_congr rfl fun g _ => by push_cast; ring
  obtain ⟨x, hx, hΦ⟩ := laurent_integrality s _ hom' J
    ((-nb) • (toLaurent (X * v) + invert (toLaurent (X * v)) + nb • D)) ms hms a
    (by rw [e]; simp only [zsmul_eq_mul]; push_cast; linear_combination (nb : Lz) * h)
  have h0 : (form s (fun g => nb ^ 2 * om g) x J 1).coeff 0 = 0 := by
    rw [hΦ]
    simp only [AddMonoidAlgebra.coeff_smul, AddMonoidAlgebra.coeff_add,
      Finsupp.smul_apply, Finsupp.add_apply, smul_eq_mul, invert_apply, neg_zero, ct_Xe, hD]
    simp
  exact ⟨x, fun g hg => ⟨hx g hg, (ct_lemma s _ hom' x J hJ).2.1 h0 g hg⟩⟩

/-- Class step (any commutative ring S): an entry of the view is a/d, g prime with g | d and g ∤ a (lowest
terms); two responses z, z' in S with the same label (z - c a/d = z' - c' a/d, cleared by d) have c ≡ c' mod g. -/
theorem one_class {S : Type*} [CommRing S] (g a d z z' c c' : S) (hg : Prime g) (hd : g ∣ d)
    (ha : ¬ g ∣ a) (h : d * z - c * a = d * z' - c' * a) : g ∣ c - c' := by
  have : (c - c') * a = d * (z - z') := by linear_combination -h
  exact (hg.dvd_or_dvd (this ▸ hd.mul_right _)).resolve_right ha

/-- No-wrap step: a nonzero integer polynomial (the cross product) of degree
< deg f with coefficients < q in absolute value is nonzero mod (q, f), for ANY monic f and any modulus q (vacuous for q ≤ 1). -/
theorem cross_nonzero (q : ℕ) (f u : ℤ[X]) (hf : f.Monic) (hu : u ≠ 0) (hdeg : u.degree < f.degree)
    (hq : ∀ i, |u.coeff i| < q) :
    ¬ f.map (Int.castRingHom (ZMod q)) ∣ u.map (Int.castRingHom (ZMod q)) := by
  intro h
  have hl : u.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hu
  have hne : u.map (Int.castRingHom (ZMod q)) ≠ 0 := by
    intro h0
    have h1 : (u.map (Int.castRingHom (ZMod q))).coeff u.natDegree = 0 := by rw [h0]; rfl
    rw [Polynomial.coeff_map, eq_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd] at h1
    exact hl (Int.eq_zero_of_abs_lt_dvd h1 (hq _))
  have : Nontrivial (ZMod q) := Polynomial.Nontrivial.of_polynomial_ne hne
  refine (hf.map _).not_dvd_of_degree_lt hne ?_ h
  rw [hf.degree_map]
  exact lt_of_le_of_lt degree_map_le hdeg

/-- Non-vacuity: the class of denominators contains X - 1 = Φ_1. -/
example : Irreducible (X - Polynomial.C 1 : ℤ[X]) ∧
    ∃ z : ℂ, ‖z‖ = 1 ∧ aeval z (X - Polynomial.C 1 : ℤ[X]) = 0 :=
  ⟨irreducible_X_sub_C 1, 1, by simp, by simp⟩

/-- Non-vacuity: the hypothesis of form_vanishing_integral_bits holds for any d with x = J = 1 (a = d), v = 0, D = 0. -/
example (d : Lz) : ((1 : ℤ) : Lz) * form ({()} : Finset Unit) (fun _ => 1) (fun _ => d) (fun _ => 1) d +
    (toLaurent (X * 0 : ℤ[X]) + invert (toLaurent (X * 0 : ℤ[X])) + ((1 : ℤ) : Lz) * 0) * (d * invert d) = 0 := by
  simp [form]; ring

/-- The roots must lie on the circle. For d = X - 2, the view d*/d with J = 0 has the integral form 2, and is not
in Z[X,1/X]. -/
theorem root_off_circle :
    let d : Lz := T 1 - 2
    form ({()} : Finset Unit) (fun _ => 1) (fun _ => invert d) (fun _ => 0) d = 2 * (d * invert d) ∧
      ¬ ∃ y : Lz, invert d = d * y := by
  intro d
  refine ⟨by simp only [form, involutive_invert d]; simp; ring, ?_⟩
  rintro ⟨y, h⟩
  have h1 := congrArg (ev (Units.mk0 2 two_ne_zero)) h
  have h2 : ev (Units.mk0 2 two_ne_zero) 2 = 2 := map_ofNat _ 2
  have h3 : invert (2 : Lz) = 2 := map_ofNat _ 2
  simp only [d, map_sub, map_mul, invert_T, h3, h2] at h1
  simp [ev] at h1
  norm_num at h1

/-- The garbage must be a polynomial. The view x = 1 fails its claim for J = 0, yet E = 2/d with d = 1 - X cancels
its form: Φ + X E + (X E)* = 0, cleared by d d*. -/
theorem rational_garbage :
    let d : Lz := 1 - T 1
    form ({()} : Finset Unit) (fun _ => 1) (fun _ => 1) (fun _ => 0) 1 * (d * invert d) +
      (T 1 * 2 * invert d + invert (T 1 * 2) * d) = 0 ∧
      ¬ ((1 : Lz).coeff 0 = 0 ∨ (1 : Lz).coeff 0 = (0 : Lz).coeff 0) := by
  intro d
  have : (T 1 : Lz) * T (-1) = 1 := by rw [← T_add]; simp
  have h3 : invert (2 : Lz) = 2 := map_ofNat _ 2
  refine ⟨?_, by simp⟩
  simp only [d, form, sum_singleton, map_sub, map_mul, map_one, map_zero, invert_T, h3, Int.cast_one]
  linear_combination (-2 : Lz) * this

end LaurentIntegrality
#print axioms LaurentIntegrality.positivity_step
#print axioms LaurentIntegrality.laurent_integrality
#print axioms LaurentIntegrality.laurent_integrality_frac
#print axioms LaurentIntegrality.laurent_integrality_rat
#print axioms LaurentIntegrality.landau_step
#print axioms LaurentIntegrality.ct_form
#print axioms LaurentIntegrality.ct_lemma
#print axioms LaurentIntegrality.form_vanishing_integral_bits
#print axioms LaurentIntegrality.root_off_circle
#print axioms LaurentIntegrality.rational_garbage
#print axioms LaurentIntegrality.one_class
#print axioms LaurentIntegrality.cross_nonzero
