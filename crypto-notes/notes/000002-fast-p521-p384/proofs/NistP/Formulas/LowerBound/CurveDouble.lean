import NistP.Formulas.LowerBound.CurvePlace
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Data.Set.Card

/-!
# Orders under doubling and negation; four points above each point
-/
namespace NistP.LowerBound

open Polynomial WeierstrassCurve.Affine

variable {K : Type*} [Field K] {a b : K}

theorem exists_liftAlg (ξ η : RatFn a b) (he : η ^ 2 = ξ ^ 3 + cst a b a * ξ + cst a b b)
    (hinj : ∀ p : K[X], p ≠ 0 → aeval ξ p ≠ 0) :
    ∃ φ : RatFn a b →ₐ[K] RatFn a b, φ (ratX a b) = ξ ∧ φ (ratY a b) = η := by
  obtain ⟨φ, hp, hy⟩ := exists_lift (a := a) (b := b) (algebraMap K (RatFn a b)) ξ η
    (by rwa [algebraMap_ratFn, algebraMap_ratFn]) hinj
  refine ⟨⟨φ, fun c => ?_⟩, ?_, hy⟩
  · have := hp (C c)
    rw [eval₂_C] at this
    exact (congrArg φ (algebraMap_ratFn c)).trans this
  · simpa [ratX, fnX] using hp X

theorem exists_conj : ∃ φ : RatFn a b →ₐ[K] RatFn a b, φ (ratX a b) = ratX a b ∧ φ (ratY a b) = -ratY a b :=
  exists_liftAlg _ _ (by rw [neg_sq, ratY_sq]) fun _ hp => aevalX_ne hp

theorem IsPlaceAt.neg {Q : Pt a b} {ν : RatFn a b → ℤ} (h : IsPlaceAt Q ν) {φ : RatFn a b →ₐ[K] RatFn a b}
    (hx : φ (ratX a b) = ratX a b) (hy : φ (ratY a b) = -ratY a b) : IsPlaceAt (-Q) fun z => ν (φ z) := by
  refine ⟨h.ord.comp φ, fun r => ?_, fun x₀ y₀ h₀ => ?_⟩
  · simp only [hx]; exact h.inf (by rw [← neg_neg Q, r, Point.neg_zero])
  have h₁ := h₀.neg
  rw [neg_neg] at h₁
  obtain ⟨e₁, e₂, e₃⟩ := h.aff _ _ h₁
  simp only [map_sub, hx, hy, φ.commutes]
  refine ⟨fun r => e₁ (by simp [r]), fun r => e₂ (by simpa), ?_⟩
  have e : -ratY a b - algebraMap K _ y₀ = -(ratY a b - algebraMap K _ (-y₀)) := by rw [map_neg]; ring
  rwa [e, h.ord.neg (y_sub_ne _)]

/-- The numerator of `x(2 P) - c` over `4 y²`. -/
noncomputable def xQuart (a b c : K) : K[X] :=
  X ^ 4 - C (4 * c) * X ^ 3 - C (2 * a) * X ^ 2 - C (8 * b + 4 * a * c) * X + C (a ^ 2 - 4 * b * c)

theorem natDegree_xQuart (c : K) : (xQuart a b c).natDegree = 4 := by unfold xQuart; compute_degree!

theorem xQuart_ne_zero (c : K) : xQuart a b c ≠ 0 := fun h => by simpa [h] using natDegree_xQuart (a := a) (b := b) c

theorem eval_xQuart (c x : K) :
    (xQuart a b c).eval x = (3 * x ^ 2 + a) ^ 2 - 4 * (2 * x + c) * (x ^ 3 + a * x + b) := by
  simp only [xQuart, eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C]; ring

section
variable (h2 : (2 : K) ≠ 0)
include h2

theorem two_ne_ratFn : (2 : RatFn a b) ≠ 0 := by
  have := (map_ne_zero (algebraMap K (RatFn a b))).2 h2
  rwa [map_ofNat] at this

theorem dblX_sub (c : K) : lam a b ^ 2 - 2 * ratX a b - algebraMap K _ c
    = aeval (ratX a b) (xQuart a b c) / (algebraMap K _ (2 * 2) * ratY a b ^ 2) := by
  have t := two_ne_ratFn (a := a) (b := b) h2
  have y := ratY_ne_zero (a := a) (b := b)
  have e := ratY_sq (a := a) (b := b)
  simp only [xQuart, lam, map_add, map_sub, map_mul, map_pow, aeval_X, aeval_C, map_ofNat, ← algebraMap_ratFn] at e ⊢
  field_simp
  linear_combination (-4 * (2 * ratX a b + algebraMap K _ c)) * e

theorem ord_dblX_sub {ν : RatFn a b → ℤ} (h : IsOrd K ν) (c : K) :
    lam a b ^ 2 - 2 * ratX a b - algebraMap K _ c ≠ 0 ∧ ν (lam a b ^ 2 - 2 * ratX a b - algebraMap K _ c)
      = ν (aeval (ratX a b) (xQuart a b c)) - 2 * ν (ratY a b) := by
  have c0 : algebraMap K (RatFn a b) (2 * 2) ≠ 0 := (_root_.map_ne_zero _).2 (mul_ne_zero h2 h2)
  have y2 := pow_ne_zero 2 (ratY_ne_zero (a := a) (b := b))
  have q0 := aevalX_ne (a := a) (b := b) (xQuart_ne_zero (a := a) (b := b) c)
  rw [dblX_sub h2, h.div q0 (mul_ne_zero c0 y2), h.mul c0 y2, h.const (mul_ne_zero h2 h2), h.pow ratY_ne_zero]
  exact ⟨div_ne_zero q0 (mul_ne_zero c0 y2), by simp⟩

theorem ord_dblX_inf {ν : RatFn a b → ℤ} (h : IsOrd K ν) (hx : ν (ratX a b) = -2) :
    lam a b ^ 2 - 2 * ratX a b ≠ 0 ∧ ν (lam a b ^ 2 - 2 * ratX a b) = -2 := by
  have := ord_dblX_sub (a := a) (b := b) h2 h 0
  rw [map_zero, sub_zero, ord_aeval_inf h hx (xQuart_ne_zero 0), natDegree_xQuart, ord_y_inf h hx] at this
  exact this

/-- STATUS: On every curve `y² = x³ + a x + b` in characteristic not 2 the map `f(P) ↦ f(2 P)` on rational functions
exists. -/
theorem exists_isDoubling [DecidableEq (RatFn a b)] : ∃ σ : RatFn a b →ₐ[K] RatFn a b, IsDoubling σ := by
  have hy : 2 * ratY a b ≠ 0 := mul_ne_zero (two_ne_ratFn h2) ratY_ne_zero
  have hns : (short (cst a b a) (cst a b b)).Nonsingular (ratX a b) (ratY a b) := by
    rw [nonsingular_iff', short_equation_iff]
    exact ⟨ratY_sq, .inr (by simpa [short] using hy)⟩
  have hG : IsAff (.some _ _ hns : GenericPt a b) _ _ := ⟨hns, rfl⟩
  have hd := hG.double hy (l := lam a b) (div_mul_cancel₀ _ hy)
  obtain ⟨ν, h, hx⟩ := exists_inf (a := a) (b := b)
  obtain ⟨n₀, n₁⟩ := ord_dblX_inf h2 h hx
  obtain ⟨σ, ex, ey⟩ := exists_liftAlg _ _ hd.eqn fun p hp => (h.aeval_of_neg n₀ (by omega) hp).1
  exact ⟨σ, _, hG, by rwa [two_nsmul, ex, ey]⟩

theorem IsPlaceAt.double [DecidableEq K] {Q : Pt a b} {ν : RatFn a b → ℤ} (h : IsPlaceAt Q ν)
    {σ : RatFn a b →ₐ[K] RatFn a b} (hx : σ (ratX a b) = lam a b ^ 2 - 2 * ratX a b)
    (hy : σ (ratY a b) = lam a b * (ratX a b - (lam a b ^ 2 - 2 * ratX a b)) - ratY a b) :
    IsPlaceAt (Q + Q) fun z => ν (σ z) := by
  by_cases hQ : Q = 0
  · refine ⟨h.ord.comp σ, fun _ => ?_, fun _ _ r => absurd (by simp [hQ]) r.ne_zero⟩
    simp only [hx]; exact (ord_dblX_inf h2 h.ord (h.inf hQ)).2
  obtain ⟨x₁, y₁, h₁⟩ := exists_isAff hQ
  have he := h₁.eqn
  by_cases hy₁ : y₁ = 0
  · have h0 : Q + Q = 0 := h₁.add_self_eq_zero_iff.2 (by rw [hy₁, mul_zero])
    refine ⟨h.ord.comp σ, fun _ => ?_, fun _ _ r => absurd h0 r.ne_zero⟩
    have e := (ord_dblX_sub (a := a) (b := b) h2 h.ord 0).2
    have e₁ := two_mul_ord_y h₁ h.ord (h.valX h₁) hy₁
    have e₂ := (h.ord.val_ne (h.ord.val_aeval (h.valX h₁) (xQuart a b 0)) (by
      rw [eval_xQuart, ← he, hy₁]
      simpa using nonsing h₁ hy₁)).2
    rw [(h.aff _ _ h₁).1 hy₁] at e₁
    rw [map_zero, sub_zero, e₂, e₁] at e
    simp only [hx]; exact e
  have hy2 := mul_ne_zero h2 hy₁
  obtain ⟨l, hl⟩ : ∃ l : K, l * (2 * y₁) = 3 * x₁ ^ 2 + a := ⟨_, div_mul_cancel₀ _ hy2⟩
  have h₂ := h₁.double hy2 hl
  refine ⟨h.ord.comp σ, fun r => absurd r h₂.ne_zero, fun x₂ y₂ h₂' => ?_⟩
  obtain ⟨ex, ey⟩ := h₂.unique h₂'
  have he₂ := h₂'.eqn
  have vy := (h.ord.val_ne (h.valY h₁) hy₁).2
  have e := (ord_dblX_sub (a := a) (b := b) h2 h.ord x₂).2
  rw [vy, h.ord.aeval_of_pos (x_sub_ne _) (h.pos h₁) (xQuart_ne_zero x₂), (h.aff _ _ h₁).2.1 hy₁] at e
  have root : (xQuart a b x₂).IsRoot x₁ := by
    rw [IsRoot, eval_xQuart, ← he, ← hl, ← ex]; ring
  simp only [map_sub, hx, σ.commutes, e]
  refine ⟨fun r => ?_, fun r => ?_, ?_⟩
  · have hc : x₂ ^ 3 + a * x₂ + b = 0 := by rw [← he₂, r]; ring
    have hne : x₁ ≠ x₂ := fun r' => hy₁ (pow_eq_zero_iff two_ne_zero |>.1 (by rw [he, r', hc]))
    have hq : x₁ ^ 2 - 2 * x₂ * x₁ - 2 * x₂ ^ 2 - a = 0 := by
      rw [IsRoot, eval_xQuart] at root
      exact pow_eq_zero_iff two_ne_zero |>.1 (by linear_combination root + (8 * x₁ + 4 * x₂) * hc)
    have f : xQuart a b x₂ = (X - C x₁) ^ 2 * (X + C x₁ - 2 * C x₂) ^ 2 := by
      have c₁ := congrArg C hc
      have c₂ := congrArg C hq
      simp only [xQuart, map_add, map_sub, map_mul, map_pow, map_ofNat, map_zero] at c₁ c₂ ⊢
      linear_combination (-8 * X - 4 * C x₂) * c₁
        + (2 * X ^ 2 - 4 * C x₂ * X - 2 * C x₂ ^ 2 - C a - C x₁ ^ 2 + 2 * C x₂ * C x₁) * c₂
    rw [rootMultiplicity_eq_of f (by
      simp only [eval_pow, eval_sub, eval_add, eval_mul, eval_X, eval_C, eval_ofNat]
      exact pow_ne_zero _ fun r => mul_ne_zero h2 (sub_ne_zero.2 hne) (by linear_combination r))]
    rfl
  · have p₁ := (rootMultiplicity_pos (xQuart_ne_zero (a := a) (b := b) x₂)).2 root
    have p₂ : ¬1 < (xQuart a b x₂).rootMultiplicity x₁ := fun r' => by
      have d := ((one_lt_rootMultiplicity_iff_isRoot (xQuart_ne_zero x₂)).1 r').2
      simp only [IsRoot, xQuart, derivative_add, derivative_sub, derivative_mul, derivative_C, derivative_X_pow,
        derivative_X, eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C, eval_zero, eval_one] at d
      push_cast at d
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero h2 h2) hy2) r ?_
      rw [← ey]
      rw [← ex] at d
      linear_combination d - (4 * l ^ 2 - 12 * x₁) * hl - 8 * he
    have : (xQuart a b x₂).rootMultiplicity x₁ = 1 := by omega
    rw [this]; rfl
  · have vl : HasVal ν (lam a b) l := by
      have two : HasVal ν (2 : RatFn a b) (2 : K) := by simpa [map_ofNat] using IsOrd.val_const (ν := ν) (2 : K)
      have three : HasVal ν (3 : RatFn a b) (3 : K) := by simpa [map_ofNat] using IsOrd.val_const (ν := ν) (3 : K)
      have := h.ord.val_div (h.ord.val_add (h.ord.val_mul three (h.ord.val_pow (h.valX h₁) 2)) (IsOrd.val_const a))
        (h.ord.val_mul two (h.valY h₁)) hy2
      rwa [← hl, mul_div_cancel_right₀ _ hy2, algebraMap_ratFn] at this
    have two : HasVal ν (2 : RatFn a b) (2 : K) := by simpa [map_ofNat] using IsOrd.val_const (ν := ν) (2 : K)
    have v := h.ord.val_sub (h.ord.val_mul vl (h.ord.val_sub (h.valX h₁)
      (h.ord.val_sub (h.ord.val_pow vl 2) (h.ord.val_mul two (h.valX h₁))))) (h.valY h₁)
    rw [ey, ← hy] at v
    refine v.resolve_left ?_
    rw [← σ.commutes, ← map_sub]
    exact (map_ne_zero_iff σ (RingHom.injective σ.toRingHom)).2 (y_sub_ne y₂)

end

/-! ## Four points above each point -/
section Fibres
variable [DecidableEq K] (h2 : (2 : K) ≠ 0) (hD : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0)
include h2 hD

omit [DecidableEq K] in
theorem exists_pt {x y : K} (he : y ^ 2 = x ^ 3 + a * x + b) : ∃ P : Pt a b, IsAff P x y := by
  have : (short a b).Nonsingular x y := by
    rw [nonsingular_iff']
    refine ⟨(short_equation_iff x y).2 he, ?_⟩
    by_contra hc
    push Not at hc
    simp only [short] at hc
    have y0 : y = 0 := (mul_eq_zero.1 (by linear_combination hc.2 : 2 * y = 0)).resolve_left h2
    subst y0
    exact hD (by
      linear_combination (-(6 * a * x ^ 2 - 9 * b * x + 4 * a ^ 2)) * hc.1 - (-18 * a * x + 27 * b) * he)
  exact ⟨_, this, rfl⟩

omit [DecidableEq K] h2 in
theorem separable_cub : (cub a b).Separable := by
  refine ⟨C (4 * a ^ 3 + 27 * b ^ 2)⁻¹ * (-18 * C a * X + 27 * C b),
    C (4 * a ^ 3 + 27 * b ^ 2)⁻¹ * (6 * C a * X ^ 2 - 9 * C b * X + 4 * C a ^ 2), ?_⟩
  have e := congrArg C (inv_mul_cancel₀ hD)
  have d : derivative (cub a b) = 3 * X ^ 2 + C a := by
    simp only [cub, derivative_add, derivative_mul, derivative_C, derivative_X_pow, derivative_X]
    simp [map_ofNat]
  rw [d, cub]
  rw [map_mul, map_one] at e
  generalize C (4 * a ^ 3 + 27 * b ^ 2)⁻¹ = u at e ⊢
  simp only [map_add, map_mul, map_pow, map_ofNat] at e
  linear_combination e

variable [IsAlgClosed K]

theorem ncard_two_torsion : {Q : Pt a b | Q + Q = 0}.ncard = 4 := by
  have pt : ∀ e : K, ∃ P : Pt a b, e ∈ (cub a b).rootSet K → IsAff P e 0 := fun e => by
    by_cases he : e ∈ (cub a b).rootSet K
    · obtain ⟨P, hP⟩ := exists_pt h2 hD (x := e) (y := 0) (by
        have := (mem_rootSet.1 he).2
        simp only [cub, map_add, map_mul, map_pow, aeval_X, aeval_C, Algebra.algebraMap_self, RingHom.id_apply] at this
        rw [this]; ring)
      exact ⟨P, fun _ => hP⟩
    · exact ⟨0, fun h => absurd h he⟩
  choose P hP using pt
  have e : {Q : Pt a b | Q + Q = 0} = insert 0 (P '' (cub a b).rootSet K) := by
    ext Q
    constructor
    · intro hQ
      by_cases h0 : Q = 0
      · exact .inl h0
      obtain ⟨x, y, h⟩ := exists_isAff h0
      obtain rfl : y = 0 := (mul_eq_zero.1 (h.add_self_eq_zero_iff.1 hQ)).resolve_left h2
      have hx : x ∈ (cub a b).rootSet K := mem_rootSet.2 ⟨cub_ne_zero, by
        simp only [cub, map_add, map_mul, map_pow, aeval_X, aeval_C, Algebra.algebraMap_self, RingHom.id_apply]
        rw [← h.eqn]; ring⟩
      exact .inr ⟨x, hx, (hP x hx).point_eq h⟩
    · rintro (rfl | ⟨x, hx, rfl⟩)
      · simp
      · exact (hP x hx).add_self_eq_zero_iff.2 (mul_zero _)
  have c : ((cub a b).rootSet K).ncard = 3 := by
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card,
      card_rootSet_eq_natDegree (separable_cub hD) (IsAlgClosed.splits _), natDegree_cub]
  rw [e, Set.ncard_insert_of_notMem (by rintro ⟨x, hx, r⟩; exact (hP x hx).ne_zero r)
    ((rootSet_finite _ _).image _), Set.InjOn.ncard_image, c]
  intro x hx y hy r
  exact ((hP x hx).unique (r ▸ hP y hy)).1

theorem exists_half (Q : Pt a b) : ∃ P : Pt a b, P + P = Q := by
  by_cases h0 : Q = 0
  · exact ⟨0, by simp [h0]⟩
  obtain ⟨c, d, h⟩ := exists_isAff h0
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root (xQuart a b c) (by
    rw [degree_eq_natDegree (xQuart_ne_zero c), natDegree_xQuart]; norm_num)
  rw [IsRoot, eval_xQuart] at hx
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (x ^ 3 + a * x + b) two_pos
  obtain ⟨P, hP⟩ := exists_pt h2 hD hy
  have y0 : y ≠ 0 := fun r => nonsing hP r (pow_eq_zero_iff two_ne_zero |>.1 (by
    rw [← hy, r] at hx; linear_combination hx))
  have hy2 := mul_ne_zero h2 y0
  obtain ⟨l, hl⟩ : ∃ l : K, l * (2 * y) = 3 * x ^ 2 + a := ⟨_, div_mul_cancel₀ _ hy2⟩
  have e : l ^ 2 - 2 * x = c := mul_left_cancel₀ (pow_ne_zero 2 hy2) (by
    rw [← hl, ← hy] at hx; linear_combination hx)
  rcases ((hP.double hy2 hl).x_eq_iff h).1 e with r | r
  · exact ⟨P, r⟩
  · exact ⟨-P, by rw [← neg_add, r, neg_neg]⟩

theorem ncard_fibre (Q : Pt a b) : ((fun P : Pt a b => P + P) ⁻¹' {Q}).ncard = 4 := by
  obtain ⟨P₀, rfl⟩ := exists_half h2 hD Q
  rw [← ncard_two_torsion h2 hD, ← Set.ncard_image_of_injective {Q : Pt a b | Q + Q = 0} (add_left_injective P₀)]
  congr 1
  ext P
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_image, Set.mem_setOf_eq]
  constructor
  · intro h
    exact ⟨P - P₀, by rw [sub_add_sub_comm, h, sub_self], sub_add_cancel _ _⟩
  · rintro ⟨T, hT, rfl⟩
    rw [add_add_add_comm, hT, zero_add]

end Fibres

end NistP.LowerBound
