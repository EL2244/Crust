import Aggregate.Decoder.Proof.RootsCost

/-! # The search for roots as a routine: what the steps on one variable compute -/

open Polynomial

namespace Aggregate.Roots

open Aggregate.Counted Aggregate.Iop

/-! ## Lists as polynomials -/

section Poly

variable {R : Type} [CommSemiring R]

/-- The polynomial with these coefficients. -/
noncomputable def poly : List R → R[X]
  | [] => 0
  | a :: l => C a + X * poly l

@[simp] theorem poly_nil : poly ([] : List R) = 0 := rfl
@[simp] theorem poly_cons (a : R) (l : List R) : poly (a :: l) = C a + X * poly l := rfl

theorem coeff_poly : ∀ (l : List R) (i : ℕ), (poly l).coeff i = l.getD i 0
  | [], i => by simp
  | a :: l, 0 => by simp
  | a :: l, i + 1 => by simp [coeff_poly l i]

theorem poly_eq_sum (l : List R) :
    poly l = ∑ j ∈ Finset.range l.length, monomial j (l.getD j 0) := by
  ext i
  rw [coeff_poly, finsetSum_coeff]
  simp only [coeff_monomial, Finset.sum_ite_eq', Finset.mem_range]
  split_ifs with h
  · rfl
  · exact List.getD_eq_default _ _ (by omega)

theorem degree_poly_lt (l : List R) : (poly l).degree < l.length :=
  (degree_lt_iff_coeff_zero _ _).2 fun i hi => by
    rw [coeff_poly]; exact List.getD_eq_default _ _ hi

theorem poly_append (p q : List R) : poly (p ++ q) = poly p + X ^ p.length * poly q := by
  induction p with
  | nil => simp
  | cons a p ih => simp only [List.cons_append, poly_cons, ih, List.length_cons]; ring

theorem poly_join_add : ∀ p q : List R, poly (join (· + ·) p q) = poly p + poly q
  | [], q => by simp [join]
  | a :: p, [] => by simp [join]
  | a :: p, b :: q => by simp only [join, poly_cons, poly_join_add p q, C_add]; ring

theorem poly_map_mul (c : R) (p : List R) : poly (p.map (c * ·)) = C c * poly p := by
  induction p with
  | nil => simp
  | cons a p ih => simp only [List.map_cons, poly_cons, ih, C_mul]; ring

theorem poly_injective {p q : List R} (hl : p.length = q.length) (h : poly p = poly q) : p = q := by
  refine List.ext_getElem hl fun i h1 h2 => ?_
  have := congrArg (coeff · i) h
  simpa [coeff_poly, List.getD_eq_getElem?_getD, h1, h2] using this

theorem poly_eq_zero {p : List R} : poly p = 0 ↔ ∀ a ∈ p, a = 0 := by
  constructor
  · intro h a ha
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
    have := congrArg (coeff · i) h
    simpa [coeff_poly, List.getD_eq_getElem?_getD, hi] using this
  · intro h
    induction p with
    | nil => rfl
    | cons a p ih =>
      rw [poly_cons, h a (by simp), ih fun b hb => h b (by simp [hb])]; simp

theorem poly_range (p : R[X]) : poly ((List.range (p.natDegree + 1)).map p.coeff) = p := by
  ext i
  rw [coeff_poly]
  by_cases h : i < p.natDegree + 1
  · simp [List.getD_eq_getElem?_getD, h]
  · rw [List.getD_eq_default _ _ (by simpa using h), coeff_eq_zero_of_natDegree_lt (by omega)]

end Poly

variable {K : Type} [Field K] [DecidableEq K]

omit [DecidableEq K] in
theorem ofPath_eq (l : List K) : RootSearch.ofPath l = poly l := (poly_eq_sum l).symm

omit [DecidableEq K] in
theorem poly_add (p q : List K) : poly (add p q) = poly p + poly q := poly_join_add p q

theorem poly_trim : ∀ p : List K, poly (trim p) = poly p
  | [] => rfl
  | a :: p => by
      have ih := poly_trim p
      rw [trim_cons]
      split_ifs with h
      · rw [h.1] at ih; simp [h.2, ← ih]
      · simp [ih]

theorem trim_last : ∀ p : List K, trim p ≠ [] → (trim p).getLastD 0 ≠ 0
  | [], h => absurd rfl h
  | a :: p, h => by
      have ih := trim_last p
      rw [trim_cons] at h ⊢
      split_ifs at h ⊢ with h1
      · exact absurd rfl h
      · by_cases h2 : trim p = []
        · simpa [h2] using h1
        · obtain ⟨b, l, hb⟩ := List.exists_cons_of_ne_nil h2
          have := ih h2
          rw [hb] at this ⊢
          simpa using this

omit [DecidableEq K] in
theorem eq_dropLast_append {p : List K} (h : p ≠ []) : p = p.dropLast ++ [p.getLastD 0] := by
  conv_lhs => rw [← List.dropLast_append_getLast h]
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast h]; rfl

omit [DecidableEq K] in
theorem poly_last {p : List K} (h : p ≠ []) :
    poly p = poly p.dropLast + X ^ (p.length - 1) * C (p.getLastD 0) := by
  conv_lhs => rw [eq_dropLast_append h]
  simp [poly_append]

omit [DecidableEq K] in
theorem coeff_last {p : List K} (h : p ≠ []) : (poly p).coeff (p.length - 1) = p.getLastD 0 := by
  rw [poly_last h, coeff_add, coeff_eq_zero_of_degree_lt (by simpa using degree_poly_lt p.dropLast),
    mul_comm, coeff_C_mul_X_pow]
  simp

theorem natDegree_trim {p : List K} (h : trim p ≠ []) :
    (poly p).natDegree = (trim p).length - 1 := by
  have hl := List.length_pos_iff.2 h
  rw [← poly_trim]
  refine natDegree_eq_of_le_of_coeff_ne_zero ?_ (by rw [coeff_last h]; exact trim_last p h)
  refine natDegree_le_iff_coeff_eq_zero.2 fun i hi => ?_
  rw [coeff_poly]; exact List.getD_eq_default _ _ (by omega)

theorem trim_eq_nil {p : List K} : trim p = [] ↔ poly p = 0 := by
  refine ⟨fun h => by rw [← poly_trim, h]; rfl, fun h => ?_⟩
  by_contra h0
  apply trim_last p h0
  rw [← coeff_last h0, poly_trim, h, coeff_zero]

theorem length_trim_le {p : List K} {M : ℕ} (h : (poly p).degree < M) : (trim p).length ≤ M := by
  by_cases h0 : trim p = []
  · simp [h0]
  · have := natDegree_trim h0
    have h1 := (natDegree_lt_iff_degree_lt (mt trim_eq_nil.2 h0)).2 h
    omega

theorem trim_pred_le (p : List K) : (trim p).length - 1 ≤ (poly p).natDegree := by
  by_cases h0 : trim p = []
  · simp [h0]
  · exact (natDegree_trim h0).ge

/-! ## Monic polynomials -/

/-- X^n + g. -/
noncomputable def mon (g : List K) : K[X] := poly (g ++ [1])

omit [DecidableEq K] in
theorem mon_eq (g : List K) : mon g = X ^ g.length + poly g := by simp [mon, poly_append, add_comm]

omit [DecidableEq K] in
theorem monic_mon (g : List K) : (mon g).Monic := by
  rw [mon_eq]; exact monic_X_pow_add (degree_poly_lt g)

omit [DecidableEq K] in
theorem degree_mon (g : List K) : (mon g).degree = g.length := by
  rw [mon_eq, degree_add_eq_left_of_degree_lt (by simpa using degree_poly_lt g), degree_X_pow]

omit [DecidableEq K] in
theorem natDegree_mon (g : List K) : (mon g).natDegree = g.length :=
  natDegree_eq_of_degree_eq_some (degree_mon g)

omit [DecidableEq K] in
theorem val_powers (a : K) : ∀ i, (powers a i).val = (a ^ 2 ^ i, a ^ (2 ^ (i + 1) - 2))
  | 0 => by simp [powers]
  | i + 1 => by
      simp only [powers, val_bind, val_mul, val_pure, val_powers a i, ← pow_add]
      have : 2 ≤ 2 ^ (i + 1) := by rw [pow_succ]; have := Nat.one_le_two_pow (n := i); omega
      congr 2 <;> simp only [pow_succ] at this ⊢ <;> omega

omit [DecidableEq K] in
theorem mon_monic [Fintype K] {e : ℕ} (hK : Fintype.card K = 2 ^ e) {p : List K} (h : p ≠ [])
    (hl : p.getLastD 0 ≠ 0) : Associated (mon (monic e p).val) (poly p) := by
  have h1 : 1 < 2 ^ e := hK ▸ Fintype.one_lt_card
  have he : e - 1 + 1 = e := by
    rcases e with _ | e
    · simp at h1
    · rfl
  have hi : p.getLastD 0 ^ (2 ^ e - 2) * p.getLastD 0 = 1 := by
    rw [← pow_succ, ← FiniteField.pow_card_sub_one_eq_one _ hl, hK]; congr 1; omega
  have : mon (monic e p).val = C (p.getLastD 0 ^ (2 ^ e - 2)) * poly p := by
    rw [mon_eq, length_monic, poly_last h, mul_add, mul_left_comm, ← C_mul, hi]
    simp only [monic, val_bind, val_powers, val_scale, poly_map_mul, he, map_one, mul_one, add_comm]
  rw [this]
  exact associated_unit_mul_left _ _ (isUnit_C.2 (IsUnit.mk0 _ (pow_ne_zero _ hl)))

variable [CharP K 2]

omit [DecidableEq K] in
theorem poly_square : ∀ p : List K, poly (square p).val = poly p ^ 2
  | [] => by simp [square]
  | a :: p => by
      simp only [square, val_bind, val_mul, val_pure, poly_cons, poly_square p, CharTwo.add_sq, C_mul,
        map_zero]
      ring

omit [DecidableEq K] in
theorem divide_spec (g : List K) : ∀ p : List K,
    poly p = mon g * poly (divide g p).val.1 + poly (divide g p).val.2
  | [] => by simp [divide]
  | a :: p => by
      have ih := divide_spec g p
      obtain ⟨h1, h2, -⟩ := divide_sizes g p
      by_cases h : (divide g p).val.2.length < g.length
      · have h0 : (divide g p).val.1 = [] := List.length_eq_zero_iff.1 (by omega)
        rw [h0] at ih
        simp [divide, h, ih]
      · have hr : (a :: (divide g p).val.2).length = g.length + 1 := by simp; omega
        have hp := poly_last (p := a :: (divide g p).val.2) (by simp)
        rw [← coeff_last (by simp), coeff_poly, List.dropLast_eq_take, hr, Nat.add_sub_cancel,
          poly_cons] at hp
        simp only [divide, h, if_false, val_bind, val_pure, val_scale, poly_cons, poly_add,
          poly_map_mul]
        have h2 : (2 : K[X]) = 0 := CharTwo.two_eq_zero
        rw [mon_eq] at ih ⊢
        linear_combination X * ih + hp -
          C ((a :: (divide g p).val.2).getD g.length 0) * poly g * h2

omit [DecidableEq K] in
theorem squareMod_spec (g t : List K) : mon g ∣ poly t ^ 2 - poly (squareMod g t).val := by
  refine ⟨poly (divide g (square t).val).val.1, ?_⟩
  have := divide_spec g (square t).val
  rw [poly_square] at this
  simp only [squareMod, val_bind, val_pure]
  linear_combination this

omit [DecidableEq K] in
theorem frobenius_spec (g : List K) : ∀ (i : ℕ) (t : List K),
    mon g ∣ poly t ^ 2 ^ i - poly (frobenius g i t).val
  | 0, t => by simp [frobenius]
  | i + 1, t => by
      have h1 := (squareMod_spec g t).trans (sub_dvd_pow_sub_pow _ _ (2 ^ i))
      have h2 := dvd_add h1 (frobenius_spec g i (squareMod g t).val)
      rw [sub_add_sub_cancel, ← pow_mul, ← pow_succ'] at h2
      simpa only [frobenius, val_bind] using h2

omit [DecidableEq K] in
theorem trace_spec (g : List K) : ∀ (i : ℕ) (t : List K),
    mon g ∣ ∑ j ∈ Finset.range (i + 1), poly t ^ 2 ^ j - poly (trace g i t).val
  | 0, t => by simp [trace]
  | i + 1, t => by
      have h1 : mon g ∣ ∑ j ∈ Finset.range (i + 1),
          ((poly t ^ 2) ^ 2 ^ j - poly (squareMod g t).val ^ 2 ^ j) :=
        Finset.dvd_sum fun j _ => (squareMod_spec g t).trans (sub_dvd_pow_sub_pow _ _ _)
      have h2 := dvd_add h1 (trace_spec g i (squareMod g t).val)
      rw [Finset.sum_sub_distrib, sub_add_sub_cancel] at h2
      simp only [trace, val_bind, val_pure, poly_add]
      convert h2 using 1
      rw [Finset.sum_range_succ']
      simp only [← pow_mul, ← pow_succ', pow_zero, pow_one]
      ring

theorem euclid_spec_of [Fintype K] {e : ℕ} (hK : Fintype.card K = 2 ^ e) :
    ∀ (s : ℕ) (g r : List K), r.length ≤ s →
      ∀ c, c ∣ mon (euclid e g r).val ↔ c ∣ mon g ∧ c ∣ poly r
  | 0, g, r, h, c => by
      rw [List.length_eq_zero_iff.1 (Nat.le_zero.1 h), euclid_zero e g rfl]; simp
  | s + 1, g, r, h, c => by
      by_cases h0 : trim r = []
      · simp [euclid_zero e g h0, trim_eq_nil.1 h0]
      · have ha := mon_monic hK h0 (trim_last r h0)
        rw [poly_trim] at ha
        have hl := length_trim r
        have hr := length_rem (monic e (trim r)).val (g ++ [1])
        rw [length_monic] at hr
        have hd := divide_spec (monic e (trim r)).val (g ++ [1])
        rw [(euclid_step e g h0).1, euclid_spec_of hK s _ _ (by omega), ← ha.dvd_iff_dvd_right, mon, mon, hd, ← mon, and_comm,
          and_comm (a := c ∣ _ + _)]
        rw [and_comm]
        exact and_congr_right fun h1 => (dvd_add_right (h1.mul_right _)).symm

theorem euclid_spec [Fintype K] {e : ℕ} (hK : Fintype.card K = 2 ^ e) (g r : List K) (c : K[X]) :
    c ∣ mon (euclid e g r).val ↔ c ∣ mon g ∧ c ∣ poly r :=
  euclid_spec_of hK _ g r le_rfl c

end Aggregate.Roots
