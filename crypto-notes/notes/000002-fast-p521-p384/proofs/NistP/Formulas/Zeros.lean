import NistP.Spec.Short

/-!
# The zeros of a function add up to the point at infinity

A function `u(x) y - q(x)` on the curve `y^2 = f(x) = x^3 + a x + b` has the norm
`f u^2 - q^2`, a polynomial in `x`. If the norm splits as `k (X - x₁) ⋯ (X - xₙ)` and
`u(xᵢ) ≠ 0`, the zeros of the function are the points `(xᵢ, q(xᵢ) / u(xᵢ))`, with the
multiplicities that the norm shows, and they add up to the point at infinity. Lines
(`u = 1`, `q` linear) give the group law; parabolas add three points in one step, and
`(x + c) y - q(x)` four.

The proof composes ideals of the coordinate ring as in Cantor's algorithm,
`(v, Y - w) (n, Y - w) = (v n, Y - w)`, and uses that Mathlib's map from points to ideal
classes is an injective homomorphism.

Sources: the statement is Abel's theorem in genus one; D. G. Cantor, Math. Comp. 48 (1987), for the
composition; C. Costello, K. Lauter, ePrint 2011/306, for its use in explicit formulas.
-/
namespace NistP

open Polynomial WeierstrassCurve.Affine WeierstrassCurve.Affine.CoordinateRing
open WeierstrassCurve (Affine)
open scoped Polynomial.Bivariate

/-- Composition of two ideals in Mumford form, in any commutative ring. -/
theorem span_pair_compose {R : Type*} [CommRing R] {v n t d k r s e : R}
    (ht : t * t + d * t = v * n * k) (hb : r * v + s * n + e * d = 1) :
    Ideal.span {v, t} * Ideal.span {n, t} = Ideal.span {v * n, t} := by
  apply le_antisymm
  · rw [Ideal.span_pair_mul_span_pair, Ideal.span_le]
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rw [SetLike.mem_coe, Ideal.mem_span_pair]
    rcases hz with rfl | rfl | rfl | rfl
    · exact ⟨1, 0, by ring⟩
    · exact ⟨0, v, by ring⟩
    · exact ⟨0, n, by ring⟩
    · exact ⟨0, t, by ring⟩
  · have hv : v ∈ Ideal.span {v, t} := Ideal.subset_span (by simp)
    have ht₁ : t ∈ Ideal.span {v, t} := Ideal.subset_span (by simp)
    have hn : n ∈ Ideal.span {n, t} := Ideal.subset_span (by simp)
    have ht₂ : t ∈ Ideal.span {n, t} := Ideal.subset_span (by simp)
    rw [Ideal.span_le]
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    · exact Ideal.mul_mem_mul hv hn
    · have : z = r * (v * z) + s * (z * n) + e * k * (v * n) - e * (z * z) := by
        linear_combination (-z) * hb + e * ht
      rw [SetLike.mem_coe]
      suffices h : r * (v * z) + s * (z * n) + e * k * (v * n) - e * (z * z)
        ∈ Ideal.span {v, z} * Ideal.span {n, z} by rwa [← this] at h
      refine Ideal.sub_mem _ (Ideal.add_mem _ (Ideal.add_mem _ ?_ ?_) ?_) ?_ <;>
        apply Ideal.mul_mem_left
      exacts [Ideal.mul_mem_mul hv ht₂, Ideal.mul_mem_mul ht₁ hn, Ideal.mul_mem_mul hv hn,
        Ideal.mul_mem_mul ht₁ ht₂]

variable {F : Type*} [Field F] {a b : F}

/-- The right side of the curve equation as a polynomial. -/
noncomputable def cubic (a b : F) : F[X] := X ^ 3 + C a * X + C b

theorem mk_Y_sq : (mk (short a b) Y) ^ 2 = mk (short a b) (C (cubic a b)) := by
  have h : mk (short a b) (short a b).polynomial = 0 := AdjoinRoot.mk_self
  have e : (short a b).polynomial = Y ^ 2 - C (cubic a b) := by
    simp [short, Affine.polynomial, cubic]
  have h' := congrArg (CoordinateRing.mk (short a b)) e
  rw [h, map_sub, map_pow] at h'
  exact (sub_eq_zero.1 h'.symm)

theorem IsAff.not_singular {P : Pt a b} {x y : F} (h : IsAff P x y) :
    ¬(2 * y = 0 ∧ 3 * x ^ 2 + a = 0) := by
  obtain ⟨h, -⟩ := h
  rw [Affine.nonsingular_iff'] at h
  rintro ⟨h1, h2⟩
  rcases h.2 with h | h <;> apply h <;> simp only [short]
  · linear_combination -h2
  · linear_combination h1

theorem isAff_of_not_singular {x y : F} (he : y ^ 2 = x ^ 3 + a * x + b)
    (h : ¬(2 * y = 0 ∧ 3 * x ^ 2 + a = 0)) : ∃ P : Pt a b, IsAff P x y := by
  have : (short a b).Nonsingular x y := by
    rw [Affine.nonsingular_iff']
    refine ⟨(short_equation_iff x y).2 he, ?_⟩
    by_contra hc
    push Not at hc
    simp only [short] at hc
    exact h ⟨by linear_combination hc.2, by linear_combination -hc.1⟩
  exact ⟨_, this, rfl⟩

theorem exists_bezout_X_sub_C {p : F[X]} {c : F} (hp : p.eval c ≠ 0) :
    ∃ r s : F[X], r * (X - C c) + s * p = 1 := by
  refine ⟨-C (p.eval c)⁻¹ * (p /ₘ (X - C c)), C (p.eval c)⁻¹, ?_⟩
  have h1 := modByMonic_add_div p (X - C c)
  rw [modByMonic_X_sub_C_eq_C_eval] at h1
  have h2 : C (p.eval c)⁻¹ * C (p.eval c) = (1 : F[X]) := by
    rw [← C_mul, inv_mul_cancel₀ hp, C_1]
  linear_combination h2 - C (p.eval c)⁻¹ * h1

variable [DecidableEq F]

/-- The class of a sum of points `(xᵢ, w(xᵢ))` is that of the ideal `(∏ (X - xᵢ), Y - w)`. -/
theorem toClass_sum_mumford (w : F[X]) (l : List (Pt a b × F))
    (hl : ∀ t ∈ l, IsAff t.1 t.2 (w.eval t.2))
    (hd : (l.map fun t => X - C t.2).prod ∣ cubic a b - w ^ 2) :
    ∃ I : (FractionalIdeal (nonZeroDivisors (short a b).CoordinateRing)
        (short a b).FunctionField)ˣ,
      I.val = FractionalIdeal.coeIdeal
          (Ideal.span {mk (short a b) (C (l.map fun t => X - C t.2).prod), YClass (short a b) w}) ∧
        Point.toClass (l.map (·.1)).sum = Additive.ofMul (ClassGroup.mk _ I) := by
  induction l with
  | nil =>
    refine ⟨1, ?_, by simp⟩
    have : (Ideal.span {mk (short a b) (C 1), YClass (short a b) w} :
        Ideal (short a b).CoordinateRing) = ⊤ := by
      rw [Ideal.eq_top_iff_one]; exact Ideal.subset_span (by simp)
    simp only [List.map_nil, List.prod_nil, this]
    simp
  | cons t l ih =>
    obtain ⟨P, c⟩ := t
    simp only [List.map_cons, List.prod_cons, List.sum_cons] at hd ⊢
    set n := (l.map fun t => X - C t.2).prod with hn
    obtain ⟨I, hI, hc⟩ := ih (fun t ht => hl t (List.mem_cons_of_mem _ ht))
      (dvd_of_mul_left_dvd hd)
    have hP := hl (P, c) List.mem_cons_self
    have hns := hP.not_singular
    obtain ⟨hP, hPe⟩ := hP
    simp only at hP hPe hns
    obtain ⟨k, hk⟩ := hd
    -- a Bezout relation between X - c, n and 2 w
    have hb : ∃ r s e : F[X], r * (X - C c) + s * n + e * (2 * w) = 1 := by
      by_cases h0 : n.eval c = 0
      · have h2 : (2 * w).eval c ≠ 0 := by
          intro h2
          simp only [eval_mul, eval_ofNat] at h2
          apply hns
          refine ⟨h2, ?_⟩
          have := congrArg (fun p => (derivative p).eval c) hk
          simp [cubic, h0, derivative_sq] at this
          linear_combination this + (derivative w).eval c * h2
        obtain ⟨r, e, h⟩ := exists_bezout_X_sub_C h2
        exact ⟨r, 0, e, by linear_combination h⟩
      · obtain ⟨r, s, h⟩ := exists_bezout_X_sub_C h0
        exact ⟨r, s, 0, by linear_combination h⟩
    obtain ⟨r, s, e, hb⟩ := hb
    let φ : F[X] →+* (short a b).CoordinateRing := (CoordinateRing.mk (short a b)).comp C
    have hφ : ∀ p, mk (short a b) (C p) = φ p := fun _ => rfl
    have hY : YClass (short a b) w = mk (short a b) Y - φ w := by
      rw [YClass, map_sub, hφ]
    have e1 : XYIdeal (short a b) c (C (w.eval c))
        = Ideal.span {φ (X - C c), YClass (short a b) w} := by
      have h1 := modByMonic_add_div w (X - C c)
      rw [modByMonic_X_sub_C_eq_C_eval] at h1
      have h2 : YClass (short a b) (C (w.eval c))
          = YClass (short a b) w + φ (X - C c) * φ (w /ₘ (X - C c)) := by
        rw [hY, YClass, map_sub, hφ, ← map_mul]
        have := congrArg φ h1
        rw [map_add] at this
        linear_combination -this
      rw [XYIdeal, h2, show XClass (short a b) c = φ (X - C c) from rfl,
        Ideal.span_pair_add_left_mul]
    refine ⟨XYIdeal' hP * I, ?_, ?_⟩
    · rw [Units.val_mul, XYIdeal'_eq, hI, ← FractionalIdeal.coeIdeal_mul, e1, hφ, hφ, map_mul]
      congr 1
      apply span_pair_compose (d := φ (2 * w)) (k := φ k) (r := φ r) (s := φ s) (e := φ e)
      · have h1 := mk_Y_sq (a := a) (b := b)
        have h2 := congrArg φ hk
        rw [hφ] at h1
        simp only [map_sub, map_mul, map_pow, map_ofNat] at h2 ⊢
        rw [hY]
        linear_combination h1 + h2
      · simpa only [map_add, map_mul, map_one] using congrArg φ hb
    · rw [map_add, hc, hPe, Point.toClass_some, map_mul]
      rfl

/-- STATUS: if the norm `f u^2 - q^2` of the function `u(x) y - q(x)` is a non-zero constant times
`∏ (X - xᵢ)`, and the points `Pᵢ = (xᵢ, yᵢ)` are zeros of the function with `u(xᵢ) ≠ 0`, then the
`Pᵢ` add up to the point at infinity. -/
theorem sum_zeros_eq_zero (u q : F[X]) {k : F} (hk : k ≠ 0) (l : List (Pt a b × F × F))
    (hl : ∀ t ∈ l, IsAff t.1 t.2.1 t.2.2 ∧ t.2.2 * u.eval t.2.1 = q.eval t.2.1 ∧ u.eval t.2.1 ≠ 0)
    (hN : cubic a b * u ^ 2 - q ^ 2 = C k * (l.map fun t => X - C t.2.1).prod) :
    (l.map (·.1)).sum = 0 := by
  have hcop : IsCoprime u (l.map fun t => X - C t.2.1).prod := by
    clear hN
    induction l with
    | nil => simpa using isCoprime_one_right
    | cons t l ih =>
      rw [List.map_cons, List.prod_cons]
      refine IsCoprime.mul_right ?_ (ih fun t ht => hl t (List.mem_cons_of_mem _ ht))
      obtain ⟨r, s, h⟩ := exists_bezout_X_sub_C (hl t List.mem_cons_self).2.2
      exact ⟨s, r, by linear_combination h⟩
  have hroot : ∀ t ∈ l, ((l.map fun t : Pt a b × F × F => X - C t.2.1).prod).eval t.2.1 = 0 := by
    intro t ht
    have : X - C t.2.1 ∣ (l.map fun t => X - C t.2.1).prod :=
      List.dvd_prod (List.mem_map.2 ⟨t, ht, rfl⟩)
    exact dvd_iff_isRoot.1 this
  have hmap : ((l.map fun t => (t.1, t.2.1)).map fun t : Pt a b × F => X - C t.2)
      = l.map fun t => X - C t.2.1 := by rw [List.map_map]; rfl
  have hmap' : ((l.map fun t => (t.1, t.2.1)).map fun t : Pt a b × F => t.1) = l.map (·.1) := by
    rw [List.map_map]; rfl
  set n := (l.map fun t => X - C t.2.1).prod with hn
  obtain ⟨s, r, hb⟩ := hcop
  obtain ⟨I, hI, hc⟩ := toClass_sum_mumford (q * s) (l.map fun t => (t.1, t.2.1))
    (by
      intro t' ht'
      obtain ⟨t, ht, rfl⟩ := List.mem_map.1 ht'
      obtain ⟨h1, h2, -⟩ := hl t ht
      have h3 := congrArg (eval t.2.1) hb
      simp only [eval_add, eval_mul, hroot t ht, eval_one] at h3
      have : (q * s).eval t.2.1 = t.2.2 := by
        rw [eval_mul]; linear_combination (-s.eval t.2.1) * h2 + t.2.2 * h3
      rw [this]; exact h1)
    (by
      rw [hmap]
      exact ⟨C k * s ^ 2 + cubic a b * r * (1 + s * u), by
        linear_combination s ^ 2 * hN - cubic a b * (1 + s * u) * hb⟩)
  rw [hmap] at hI
  rw [hmap'] at hc
  rw [← Point.toClass_eq_zero, hc, ofMul_eq_zero, ClassGroup.mk_eq_one_of_coe_ideal hI]
  let φ : F[X] →+* (short a b).CoordinateRing := (CoordinateRing.mk (short a b)).comp C
  have hφ : ∀ p, mk (short a b) (C p) = φ p := fun _ => rfl
  have hY : YClass (short a b) (q * s) = mk (short a b) Y - φ q * φ s := by
    rw [YClass, map_sub, hφ, map_mul]
  have h1 := mk_Y_sq (a := a) (b := b)
  have h2 := congrArg φ hN
  have h3 := congrArg φ hb
  have h4 : φ (C k⁻¹) * φ (C k) = 1 := by
    rw [← map_mul, ← C_mul, inv_mul_cancel₀ hk, C_1, map_one]
  rw [hφ] at h1
  simp only [map_sub, map_add, map_mul, map_pow, map_one] at h2 h3
  have hn' : φ n = (φ (C k⁻¹) * (φ u * mk (short a b) Y + φ q)) * (φ u * mk (short a b) Y - φ q) := by
    linear_combination (-φ (C k⁻¹)) * h2 - φ (C k⁻¹) * φ u ^ 2 * h1 - φ n * h4
  refine ⟨φ u * mk (short a b) Y - φ q, ?_, ?_⟩
  · intro h0
    rw [h0, mul_zero] at hn'
    have hm : n.Monic := by
      rw [hn]
      clear * -
      induction l with
      | nil => simp
      | cons t l ih => rw [List.map_cons, List.prod_cons]; exact (monic_X_sub_C _).mul ih
    have := smul_basis_eq_zero (W' := short a b) (p := n) (q := 0)
      (by rw [zero_smul, add_zero, smul, mul_one, hφ, hn'])
    exact hm.ne_zero this.1
  · rw [← hn, hφ, hY]
    apply le_antisymm <;> rw [Ideal.span_le] <;> intro z hz <;>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    · rw [SetLike.mem_coe, Ideal.mem_span_singleton']
      rcases hz with rfl | rfl
      · exact ⟨_, hn'.symm⟩
      · exact ⟨φ s + φ r * mk (short a b) Y * (φ (C k⁻¹) * (φ u * mk (short a b) Y + φ q)), by
          linear_combination mk (short a b) Y * h3 - φ r * mk (short a b) Y * hn'⟩
    · rw [SetLike.mem_coe, Ideal.mem_span_pair, hz]
      exact ⟨-(φ r * φ q), φ u, by linear_combination (-φ q) * h3⟩

/-- STATUS: under the same hypotheses with one more factor `X - x` of the norm, the zero `(x, y)` of
the function above `x` is minus the sum of the other zeros. -/
theorem isAff_last_zero (u q : F[X]) {k : F} (hk : k ≠ 0) (l : List (Pt a b × F × F))
    (hl : ∀ t ∈ l, IsAff t.1 t.2.1 t.2.2 ∧ t.2.2 * u.eval t.2.1 = q.eval t.2.1 ∧ u.eval t.2.1 ≠ 0)
    {x y : F} (hy : y * u.eval x = q.eval x) (hu : u.eval x ≠ 0)
    (hN : cubic a b * u ^ 2 - q ^ 2 = C k * ((X - C x) * (l.map fun t => X - C t.2.1).prod)) :
    IsAff (-(l.map (·.1)).sum) x y := by
  have he : y ^ 2 = x ^ 3 + a * x + b := by
    have := congrArg (eval x) hN
    simp [cubic] at this
    apply mul_right_cancel₀ (pow_ne_zero 2 hu)
    linear_combination (y * u.eval x + q.eval x) * hy - this
  have hns : ¬(2 * y = 0 ∧ 3 * x ^ 2 + a = 0) := by
    rintro ⟨h1, h2⟩
    have h3 : ((l.map fun t : Pt a b × F × F => X - C t.2.1).prod).eval x = 0 := by
      generalize (l.map fun t : Pt a b × F × F => X - C t.2.1).prod = n at hN
      have := congrArg (fun p => (derivative p).eval x) hN
      simp [cubic, derivative_sq] at this
      apply mul_left_cancel₀ hk
      linear_combination -this + u.eval x ^ 2 * h2
        + (y * u.eval x * (derivative u).eval x - u.eval x * (derivative q).eval x) * h1
        - 2 * u.eval x * (derivative u).eval x * he + 2 * (derivative q).eval x * hy
    rw [eval_list_prod, List.prod_eq_zero_iff, List.map_map, List.mem_map] at h3
    obtain ⟨t, ht, h3⟩ := h3
    obtain ⟨h4, h5, -⟩ := hl t ht
    have e1 : t.2.1 = x := by simpa [sub_eq_zero, eq_comm] using h3
    rw [e1] at h4 h5
    have e2 : t.2.2 = y := mul_right_cancel₀ hu (h5.trans hy.symm)
    rw [e2] at h4
    exact h4.not_singular ⟨h1, h2⟩
  obtain ⟨P, hP⟩ := isAff_of_not_singular he hns
  have := sum_zeros_eq_zero u q hk ((P, x, y) :: l)
    (by
      intro t ht
      rcases List.mem_cons.1 ht with rfl | ht
      exacts [⟨hP, hy, hu⟩, hl t ht])
    (by simpa using hN)
  rw [List.map_cons, List.sum_cons] at this
  rw [← eq_neg_of_add_eq_zero_left this]
  exact hP

end NistP
