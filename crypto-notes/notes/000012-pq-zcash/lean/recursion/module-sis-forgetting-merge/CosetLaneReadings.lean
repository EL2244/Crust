import SubgroupSumTest
/-! Lemma 4(a) to (c). The subgroup H has order m = n t and generator om, H_n has generator om ^ t, and g lies in H. -/
open Polynomial Finset SubgroupSumTest
namespace Pages
variable {K : Type*} [Field K]

open Classical in
lemma geom_root {y : K} {n : ℕ} (hy : y ^ n = 1) : ∑ u ∈ range n, y ^ u = if y = 1 then (n : K) else 0 := by
  split_ifs with e
  · simp [e]
  · have := mul_geom_sum y n
    rw [hy, sub_self] at this
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 e)

lemma orth {η : K} {n : ℕ} (h : IsPrimitiveRoot η n) {a b : ℕ} (ha : a < n) (hb : b < n) :
    ∑ u ∈ range n, (η ^ a / η ^ b) ^ u = if a = b then (n : K) else 0 := by
  classical
  have h0 : η ≠ 0 := h.ne_zero (by omega)
  have p : ∀ c, (η ^ c) ^ n = 1 := fun c => by rw [← pow_mul, mul_comm, pow_mul, h.pow_eq_one, one_pow]
  rw [geom_root (by rw [div_pow, p, p, div_one])]
  refine if_congr ?_ rfl rfl
  rw [div_eq_one_iff_eq (pow_ne_zero _ h0)]
  exact ⟨h.pow_inj ha hb, fun e => e ▸ rfl⟩

/-- The coefficients of F on the coset g H_n, where η generates H_n. -/
noncomputable def coef (η : K) (n : ℕ) (g : K) (F : K → K) (j : ℕ) : K :=
  (n : K)⁻¹ * ∑ u ∈ range n, ((g * η ^ u) ^ (j + 1))⁻¹ * F (g * η ^ u)

/-- (a): the coefficients give the values back. -/
theorem values_of_coef {η g : K} {n : ℕ} (h : IsPrimitiveRoot η n) (hg : g ≠ 0) (F : K → K) {u : ℕ} (hu : u < n) :
    F (g * η ^ u) = ∑ j ∈ range n, coef η n g F j * (g * η ^ u) ^ (j + 1) := by
  have h0 : η ≠ 0 := h.ne_zero (by omega)
  have hn := cast_ne (by omega) h
  have e : ∀ j, coef η n g F j * (g * η ^ u) ^ (j + 1)
      = ∑ w ∈ range n, (n : K)⁻¹ * F (g * η ^ w) * (η ^ u / η ^ w) * (η ^ u / η ^ w) ^ j := fun j => by
    rw [coef, mul_sum, sum_mul]
    refine sum_congr rfl fun w _ => ?_
    simp only [mul_pow, div_pow, pow_succ]
    field_simp
  simp_rw [e]
  rw [sum_comm, sum_eq_single u]
  · rw [← mul_sum, orth h hu hu, if_pos rfl]; field_simp
  · intro w hw ne
    rw [← mul_sum, orth h hu (mem_range.1 hw), if_neg ne.symm, mul_zero]
  · exact fun c => absurd (mem_range.2 hu) c

/-- (a): no other list gives the values. -/
theorem coef_of_values {η g : K} {n : ℕ} (h : IsPrimitiveRoot η n) (hg : g ≠ 0) (F : K → K) (a : ℕ → K)
    (hF : ∀ u < n, F (g * η ^ u) = ∑ l ∈ range n, a l * (g * η ^ u) ^ (l + 1)) {j : ℕ} (hj : j < n) :
    coef η n g F j = a j := by
  have h0 : η ≠ 0 := h.ne_zero (by omega)
  have hn := cast_ne (by omega) h
  have e : ∀ u ∈ range n, ((g * η ^ u) ^ (j + 1))⁻¹ * F (g * η ^ u)
      = ∑ l ∈ range n, a l * (g ^ l / g ^ j) * (η ^ l / η ^ j) ^ u := fun u hu => by
    rw [hF u (mem_range.1 hu), mul_sum]
    refine sum_congr rfl fun l _ => ?_
    simp only [mul_pow, div_pow, pow_succ, ← pow_mul, mul_comm u]
    field_simp
  rw [coef, sum_congr rfl e, sum_comm, sum_eq_single j]
  · rw [← mul_sum, orth h hj hj, if_pos rfl]; field_simp
  · intro l hl ne
    rw [← mul_sum, orth h (mem_range.1 hl) hj, if_neg ne, mul_zero]
  · exact fun c => absurd (mem_range.2 hj) c

/-- (X^m - 1) / (X^n - g^n) as a polynomial -/
noncomputable def quo (n t : ℕ) (g : K) : K[X] :=
  ∑ j ∈ range t, (X ^ n) ^ j * C (g ^ n) ^ (t - 1 - j)

lemma quo_spec {n t : ℕ} {g : K} (hg : g ^ (n * t) = 1) :
    quo n t g * (X ^ n - C (g ^ n)) = X ^ (n * t) - 1 := by
  unfold quo
  rw [geom_sum₂_mul, ← C_pow, ← pow_mul g, hg, ← pow_mul]; simp

lemma quo_deg (n t : ℕ) (g : K) : (quo n t g).natDegree ≤ n * (t - 1) := by
  refine natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
  rw [← C_pow, ← pow_mul]
  refine (natDegree_mul_C_le _ _).trans ?_
  rw [natDegree_X_pow]
  exact Nat.mul_le_mul_left _ (by have := mem_range.1 hj; omega)

lemma quo_on {n t : ℕ} (ht : 0 < t) {g x : K} (hg : g ^ (n * t) = 1) (e : x ^ n = g ^ n) :
    g ^ n * (quo n t g).eval x = t := by
  have : (quo n t g).eval x = t * (g ^ n) ^ (t - 1) := by
    simp only [quo, eval_finsetSum, eval_mul, eval_pow, eval_X, eval_C, e]
    exact geom_sum₂_self _ _
  obtain ⟨u, rfl⟩ : ∃ u, t = u + 1 := ⟨t - 1, by omega⟩
  rw [pow_mul, pow_succ] at hg
  rw [this, Nat.add_sub_cancel]
  linear_combination ((u + 1 : ℕ) : K) * hg

lemma quo_off {n t : ℕ} {g x : K} (hg : g ^ (n * t) = 1) (hx : x ^ (n * t) = 1) (e : x ^ n ≠ g ^ n) :
    (quo n t g).eval x = 0 := by
  have := congrArg (eval x) (quo_spec hg)
  simp only [eval_mul, eval_sub, eval_pow, eval_X, eval_C, eval_one, hx, sub_self] at this
  exact (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 e)

lemma low_deg {n t : ℕ} (hn : 0 < n) (ht : 0 < t) (c g : K) {p : K[X]} (hp : p.natDegree ≤ n - 1) :
    (C c * quo n t g * p).natDegree < n * t := by
  have h1 := (natDegree_C_mul_le c _).trans (quo_deg n t g)
  refine lt_of_le_of_lt natDegree_mul_le ?_
  obtain ⟨u, rfl⟩ : ∃ u, t = u + 1 := ⟨t - 1, by omega⟩
  simp only [Nat.add_sub_cancel, Nat.mul_add, Nat.mul_one] at *
  omega

lemma on_coset {η g : K} {n : ℕ} (h : IsPrimitiveRoot η n) (u : ℕ) : (g * η ^ u) ^ n = g ^ n := by
  rw [mul_pow, ← pow_mul η, mul_comm u, pow_mul, h.pow_eq_one, one_pow, mul_one]

/-- A sum over H of a polynomial with the factor quo is a sum over the coset. -/
lemma sum_coset {om g : K} {n t : ℕ} (hn : 0 < n) (ht : 0 < t) (h : IsPrimitiveRoot om (n * t))
    (hg : g ^ (n * t) = 1) (c : K) (p F : K[X]) :
    sumH om (n * t) (C c * quo n t g * p * F)
      = ∑ u ∈ range n, (C c * quo n t g * p * F).eval (g * (om ^ t) ^ u) := by
  classical
  have hm := Nat.mul_pos hn ht
  have hη : IsPrimitiveRoot (om ^ t) n := h.pow hm (mul_comm n t)
  have g0 : g ≠ 0 := by rintro rfl; rw [zero_pow hm.ne'] at hg; exact zero_ne_one hg
  have : NeZero (n * t) := ⟨hm.ne'⟩
  have : NeZero n := ⟨hn.ne'⟩
  rw [sumH, ← sum_image (f := fun x => (C c * quo n t g * p * F).eval x) (g := fun i => om ^ i)
      fun a ha b hb e => h.pow_inj (mem_range.1 ha) (mem_range.1 hb) e,
    ← sum_image (f := fun x => (C c * quo n t g * p * F).eval x) (g := fun u => g * (om ^ t) ^ u)
      fun a ha b hb e => hη.pow_inj (mem_range.1 ha) (mem_range.1 hb) (mul_left_cancel₀ g0 e)]
  symm
  refine sum_subset (fun x hx => ?_) fun x hx hx' => ?_
  · obtain ⟨u, -, rfl⟩ := mem_image.1 hx
    obtain ⟨i, hi, e⟩ := h.eq_pow_of_pow_eq_one (ξ := g * (om ^ t) ^ u)
      (by rw [pow_mul, on_coset hη, ← pow_mul, hg])
    exact mem_image.2 ⟨i, mem_range.2 hi, e⟩
  · obtain ⟨i, -, rfl⟩ := mem_image.1 hx
    have off : (om ^ i) ^ n ≠ g ^ n := fun e => by
      obtain ⟨u, hu, e'⟩ := hη.eq_pow_of_pow_eq_one (ξ := om ^ i / g)
        (by rw [div_pow, e, div_self (pow_ne_zero _ g0)])
      exact hx' (mem_image.2 ⟨u, mem_range.2 hu, by rw [e']; field_simp⟩)
    have := quo_off hg (by rw [← pow_mul, mul_comm, pow_mul, h.pow_eq_one, one_pow]) off
    simp [this]

local notation "Y" => (RatFunc.X : RatFunc K)
local notation "⟪" c "⟫" => RatFunc.C c
local notation "↟" p:max => algebraMap K[X] (RatFunc K) p

lemma sel_eq {n t : ℕ} (hn : 0 < n) {g : K} (hg : g ^ (n * t) = 1) :
    (Y ^ (n * t) - 1) / (Y ^ n - ⟪g ^ n⟫) = ↟(quo n t g) := by
  have ne : (↟(X ^ n - C (g ^ n) : K[X])) ≠ 0 := RatFunc.algebraMap_ne_zero (X_pow_sub_C_ne_zero hn _)
  have e := congrArg (algebraMap K[X] (RatFunc K)) (quo_spec hg)
  rw [map_mul] at e
  simp only [map_sub, map_pow (algebraMap K[X] (RatFunc K)), RatFunc.algebraMap_X, RatFunc.algebraMap_C, map_one] at e ne
  rw [div_eq_iff ne, e]

/-- The weight of (a) on the coset g H_n. -/
noncomputable def weight (n t : ℕ) (g : K) (φ : ℕ → K) : RatFunc K :=
  ⟪((n * t : ℕ) : K)⁻¹⟫ * ((Y ^ (n * t) - 1) / (Y ^ n - ⟪g ^ n⟫)) * ∑ j ∈ range n, ⟪φ j⟫ * Y ^ (n - 1 - j)

noncomputable def weightPoly (n t : ℕ) (g : K) (φ : ℕ → K) : K[X] :=
  C ((n * t : ℕ) : K)⁻¹ * quo n t g * ∑ j ∈ range n, C (φ j) * X ^ (n - 1 - j)

/-- (a): the weight is a polynomial of degree below m. -/
theorem weight_poly {n t : ℕ} (hn : 0 < n) (ht : 0 < t) {g : K} (hg : g ^ (n * t) = 1) (φ : ℕ → K) :
    weight n t g φ = ↟(weightPoly n t g φ) ∧ (weightPoly n t g φ).natDegree < n * t := by
  constructor
  · rw [weight, sel_eq hn hg, weightPoly]
    simp only [map_mul, map_sum, map_pow (algebraMap K[X] (RatFunc K)), RatFunc.algebraMap_X, RatFunc.algebraMap_C]
  · exact low_deg hn ht _ _
      (natDegree_sum_le_of_forall_le _ _ fun k _ => (natDegree_C_mul_X_pow_le _ _).trans (by omega))

/-- (a): the weight reads an inner product with the coefficients of any polynomial F on the coset. -/
theorem read_coset {om g : K} {n t : ℕ} (hn : 0 < n) (ht : 0 < t) (h : IsPrimitiveRoot om (n * t))
    (hg : g ^ (n * t) = 1) (φ : ℕ → K) (F : K[X]) :
    Sig om (n * t) (weight n t g φ * ↟F) = ∑ j ∈ range n, φ j * coef (om ^ t) n g (fun x => F.eval x) j := by
  have hm := Nat.mul_pos hn ht
  have hη : IsPrimitiveRoot (om ^ t) n := h.pow hm (mul_comm n t)
  have g0 : g ≠ 0 := by rintro rfl; rw [zero_pow hm.ne'] at hg; exact zero_ne_one hg
  have m0 := cast_ne hm h
  rw [(weight_poly hn ht hg φ).1, ← map_mul, Sig_poly, weightPoly, sum_coset hn ht h hg]
  simp only [coef, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  have hx := on_coset (g := g) hη u
  have x0 : g * (om ^ t) ^ u ≠ 0 := mul_ne_zero g0 (pow_ne_zero _ (hη.ne_zero hn.ne'))
  generalize g * (om ^ t) ^ u = x at hx x0
  have hq := quo_on ht hg hx
  simp only [eval_mul, eval_C, eval_finsetSum, eval_pow, eval_X, sum_mul]
  refine sum_congr rfl fun j hj => ?_
  have e : x ^ n = x ^ (n - 1 - j) * x ^ (j + 1) := by
    rw [← pow_add]; congr 1; have := mem_range.1 hj; omega
  rw [← hx, e] at hq
  push_cast at m0 ⊢
  have n0 := left_ne_zero_of_mul m0
  have t0 := right_ne_zero_of_mul m0
  field_simp
  linear_combination φ j * F.eval x * hq

/-- (a) for n = m. -/
theorem read_all {om : K} {m : ℕ} (hm : 0 < m) (h : IsPrimitiveRoot om m) (φ : ℕ → K) (F : K[X]) :
    Sig om m (⟪(m : K)⁻¹⟫ * (∑ j ∈ range m, ⟪φ j⟫ * Y ^ (m - 1 - j)) * ↟F)
      = ∑ j ∈ range m, φ j * coef om m 1 (fun x => F.eval x) j := by
  have := read_coset (g := 1) (t := 1) hm one_pos (by simpa using h) (one_pow _) φ F
  rw [weight, sel_eq hm (one_pow _)] at this
  simpa [quo] using this

/-- The geometric weight, with any second argument. -/
noncomputable def geo (n ι : ℕ) (b e : K) : RatFunc K :=
  (⟪e⟫ * Y⁻¹ ^ (ι * n) - 1) / (⟪b⟫ * Y⁻¹ ^ ι - 1)

/-- (b) -/
theorem geo_eq (n : ℕ) {ι : ℕ} (hι : 0 < ι) (b : K) :
    geo n ι b (b ^ n) = ∑ i ∈ range n, ⟪b ^ i⟫ * Y⁻¹ ^ (ι * i) := by
  have ne : ⟪b⟫ * Y⁻¹ ^ ι ≠ 1 := fun e => by
    have : (↟(X ^ ι - C b : K[X])) ≠ 0 := RatFunc.algebraMap_ne_zero (X_pow_sub_C_ne_zero hι _)
    apply this
    have y0 : Y ≠ 0 := RatFunc.X_ne_zero
    rw [inv_pow, mul_inv_eq_one₀ (pow_ne_zero _ y0)] at e
    simp [e]
  have := geom_sum_eq ne n
  simp only [mul_pow, ← pow_mul] at this
  simp only [geo, map_pow, this]

/-- The Lagrange kernel, with any second argument. -/
noncomputable def ker (n t : ℕ) (g v e : K) : RatFunc K :=
  ⟪g ^ n / (n * t : ℕ)⟫ * ((Y ^ (n * t) - 1) / (Y ^ n - ⟪g ^ n⟫)) *
    (1 + (⟪v⟫ * (Y / ⟪g⟫) ^ n - ⟪e⟫ * (Y / ⟪g⟫)) / (Y / ⟪g⟫ - ⟪v⟫))

/-- The coefficient of v ^ j in the kernel's last factor. -/
noncomputable def kerTerm (n : ℕ) (g : K) (j : ℕ) : K[X] := if j = 0 then 1 else (C g⁻¹ * X) ^ (n - j)

noncomputable def kerPoly (n t : ℕ) (g v : K) : K[X] :=
  C (g ^ n / (n * t : ℕ)) * quo n t g * ∑ j ∈ range n, C (v ^ j) * kerTerm n g j

/-- (c): the kernel is a polynomial of degree below m. It holds v only in the powers v ^ j with j < n. -/
theorem ker_poly {n t : ℕ} (hn : 0 < n) (ht : 0 < t) {g : K} (hg : g ^ (n * t) = 1) (v : K) :
    ker n t g v (v ^ n) = ↟(kerPoly n t g v) ∧ (kerPoly n t g v).natDegree < n * t := by
  have g0 : g ≠ 0 := by rintro rfl; rw [zero_pow (Nat.mul_pos hn ht).ne'] at hg; exact zero_ne_one hg
  constructor
  · rw [ker, sel_eq hn hg, kerPoly, map_mul, map_mul, RatFunc.algebraMap_C]
    congr 1
    have z : Y / ⟪g⟫ = ↟(C g⁻¹ * X : K[X]) := by
      rw [map_mul, RatFunc.algebraMap_C, RatFunc.algebraMap_X, map_inv₀, div_eq_inv_mul]
    have ne : (↟(C g⁻¹ * X : K[X])) - ⟪v⟫ ≠ 0 := by
      rw [← RatFunc.algebraMap_C, ← map_sub]
      refine RatFunc.algebraMap_ne_zero fun e => ?_
      have := congrArg (fun p => coeff p 1) e
      simp [coeff_C, g0] at this
    obtain ⟨u, rfl⟩ : ∃ u, n = u + 1 := ⟨n - 1, by omega⟩
    rw [z, sum_range_succ', add_comm, map_add]
    congr 1
    · rw [div_eq_iff ne]
      generalize hZ : (↟(C g⁻¹ * X : K[X])) = Z
      have := geom_sum₂_mul ⟪v⟫ Z u
      have e : (↟(∑ k ∈ range u, C (v ^ (k + 1)) * kerTerm (u + 1) g (k + 1)))
          = ⟪v⟫ * Z * ∑ k ∈ range u, ⟪v⟫ ^ k * Z ^ (u - 1 - k) := by
        rw [map_sum, mul_sum]
        refine sum_congr rfl fun k hk => ?_
        rw [kerTerm, if_neg (by omega), map_mul, map_pow (algebraMap K[X] (RatFunc K)), hZ, RatFunc.algebraMap_C, map_pow,
          show u + 1 - (k + 1) = (u - 1 - k) + 1 by have := mem_range.1 hk; omega]
        ring
      rw [e, map_pow]
      linear_combination (⟪v⟫ * Z) * this
    · simp [kerTerm]
  · refine low_deg hn ht _ _ (natDegree_sum_le_of_forall_le _ _ fun j hj => (natDegree_C_mul_le _ _).trans ?_)
    unfold kerTerm
    split_ifs with j0
    · simp
    · rw [mul_pow, ← C_pow]
      exact (natDegree_C_mul_X_pow_le _ _).trans (by omega)

lemma basis_eval {η : K} {n : ℕ} (h : IsPrimitiveRoot η n) {u : ℕ} (hu : u < n) (v : K) :
    (Lagrange.basis (range n) (fun i => η ^ i) u).eval v = (n : K)⁻¹ * ∑ j ∈ range n, (v / η ^ u) ^ j := by
  have inj : Set.InjOn (fun i => η ^ i) (range n) := fun a ha b hb e =>
    h.pow_inj (mem_range.1 ha) (mem_range.1 hb) e
  have hn := cast_ne (by omega) h
  have e : Lagrange.basis (range n) (fun i => η ^ i) u
      = ∑ j ∈ range n, C ((n : K)⁻¹ * (η ^ u)⁻¹ ^ j) * X ^ j := by
    refine eq_of_degrees_lt_of_eval_index_eq (range n) inj ?_ ?_ fun i hi => ?_
    · rw [Lagrange.degree_basis inj (mem_range.2 hu), card_range]
      exact_mod_cast (by omega : n - 1 < n)
    · rw [card_range]
      refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (by simp)).2 fun j hj => ?_)
      exact (degree_C_mul_X_pow_le _ _).trans_lt (by exact_mod_cast mem_range.1 hj)
    · have o := orth h (mem_range.1 hi) hu
      have : eval (η ^ i) (∑ j ∈ range n, C ((n : K)⁻¹ * (η ^ u)⁻¹ ^ j) * X ^ j)
          = (n : K)⁻¹ * ∑ j ∈ range n, (η ^ i / η ^ u) ^ j := by
        simp only [eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, mul_sum]
        exact sum_congr rfl fun j _ => by rw [div_eq_mul_inv, mul_pow]; ring
      rw [this, o]
      split_ifs with c
      · rw [c, Lagrange.eval_basis_self inj (mem_range.2 hu), inv_mul_cancel₀ hn]
      · rw [Lagrange.eval_basis_of_ne (fun e => c e.symm) hi, mul_zero]
  rw [e]
  simp only [eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, mul_sum]
  exact sum_congr rfl fun j _ => by rw [div_eq_mul_inv, mul_pow]; ring

/-- (c): on the coset the values are those of the Lagrange polynomials of H_n at v, and elsewhere on H they are 0. -/
theorem ker_values {om g : K} {n t : ℕ} (hn : 0 < n) (ht : 0 < t) (h : IsPrimitiveRoot om (n * t))
    (hg : g ^ (n * t) = 1) (v : K) :
    (∀ u < n, (kerPoly n t g v).eval (g * (om ^ t) ^ u)
      = (Lagrange.basis (range n) (fun i => (om ^ t) ^ i) u).eval v) ∧
    ∀ x, x ^ (n * t) = 1 → x ^ n ≠ g ^ n → (kerPoly n t g v).eval x = 0 := by
  have hm := Nat.mul_pos hn ht
  have hη : IsPrimitiveRoot (om ^ t) n := h.pow hm (mul_comm n t)
  have g0 : g ≠ 0 := by rintro rfl; rw [zero_pow hm.ne'] at hg; exact zero_ne_one hg
  have m0 := cast_ne hm h
  refine ⟨fun u hu => ?_, fun x hx off => by simp [kerPoly, quo_off hg hx off]⟩
  have hq := quo_on ht hg (on_coset (g := g) hη u)
  have hy := on_coset (g := 1) hη u
  have y0 : (om ^ t) ^ u ≠ 0 := pow_ne_zero _ (hη.ne_zero hn.ne')
  rw [basis_eval hη hu]
  generalize (om ^ t) ^ u = y at hq hy y0
  rw [one_mul, one_pow] at hy
  have e : eval (g * y) (∑ j ∈ range n, C (v ^ j) * kerTerm n g j) = ∑ j ∈ range n, (v / y) ^ j := by
    rw [eval_finsetSum]
    refine sum_congr rfl fun j hj => ?_
    unfold kerTerm
    split_ifs with j0
    · simp [j0]
    · rw [eval_mul, eval_C, eval_pow, eval_mul, eval_C, eval_X, inv_mul_cancel_left₀ g0,
        pow_sub₀ _ y0 (mem_range.1 hj).le, hy, div_pow]
      ring
  rw [kerPoly, eval_mul, eval_mul, eval_C, e]
  congr 1
  push_cast at m0 ⊢
  have n0 := left_ne_zero_of_mul m0
  have t0 := right_ne_zero_of_mul m0
  field_simp
  linear_combination hq

/-- (c) in use: the kernel evaluates at v the data that a polynomial W holds as values on the coset. -/
theorem ker_reads {om g : K} {n t : ℕ} (hn : 0 < n) (ht : 0 < t) (h : IsPrimitiveRoot om (n * t))
    (hg : g ^ (n * t) = 1) (v : K) (W : K[X]) :
    Sig om (n * t) (ker n t g v (v ^ n) * ↟W) = ∑ u ∈ range n,
      (Lagrange.basis (range n) (fun i => (om ^ t) ^ i) u).eval v * W.eval (g * (om ^ t) ^ u) := by
  rw [(ker_poly hn ht hg v).1, ← map_mul, Sig_poly, kerPoly, sum_coset hn ht h hg]
  refine sum_congr rfl fun u hu => ?_
  rw [eval_mul, ← (ker_values hn ht h hg v).1 u (mem_range.1 hu), kerPoly]
end Pages
#print axioms Pages.values_of_coef
#print axioms Pages.coef_of_values
#print axioms Pages.weight_poly
#print axioms Pages.read_coset
#print axioms Pages.read_all
#print axioms Pages.geo_eq
#print axioms Pages.ker_poly
#print axioms Pages.ker_values
#print axioms Pages.ker_reads
