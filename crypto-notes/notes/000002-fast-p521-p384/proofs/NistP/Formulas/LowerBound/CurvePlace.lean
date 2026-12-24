import NistP.Formulas.LowerBound.CurveFn

/-!
# The order of a function at a point of the curve: existence and uniqueness
-/
namespace NistP.LowerBound

open Polynomial WeierstrassCurve.Affine

variable {K : Type*} [Field K] {a b : K}

theorem aevalX_ne {p : K[X]} (hp : p ≠ 0) : aeval (ratX a b) p ≠ 0 := by
  rw [← toRat_ofX]
  exact (map_ne_zero_iff _ toRat_injective).2 ((map_ne_zero_iff _ ofX_injective).2 hp)

theorem x_sub_ne (c : K) : ratX a b - algebraMap K _ c ≠ 0 := by
  simpa using aevalX_ne (a := a) (b := b) (X_sub_C_ne_zero c)

theorem ratX_ne_zero : ratX a b ≠ 0 := by simpa using x_sub_ne (a := a) (b := b) 0

theorem toRat_rep (p q : K[X]) :
    toRat a b (ofX a b p + ofX a b q * fnY a b) = aeval (ratX a b) p + aeval (ratX a b) q * ratY a b := by
  rw [map_add, map_mul, toRat_ofX, toRat_ofX, ratY]

theorem y_sub_eq (c : K) :
    ratY a b - algebraMap K _ c = toRat a b (ofX a b (-C c) + ofX a b 1 * fnY a b) := by
  rw [toRat_rep]; simp [sub_eq_neg_add]

theorem y_sub_ne (c : K) : ratY a b - algebraMap K _ c ≠ 0 := by
  rw [y_sub_eq]
  exact (map_ne_zero_iff _ toRat_injective).2 fun h => one_ne_zero (eq_zero_of_parts h).2

theorem ratY_sq' : ratY a b ^ 2 = aeval (ratX a b) (cub a b) := by
  rw [ratY, ← map_pow, fnY_sq', toRat_ofX]

theorem norm_rep (p q : K[X]) :
    Algebra.norm K[X] (ofX a b p + ofX a b q * fnY a b) = p ^ 2 - q ^ 2 * cub a b := by
  have e : ofX a b p + ofX a b q * fnY a b = p • (1 : Fn a b) + q • CoordinateRing.mk (short a b) X := by
    simp only [CoordinateRing.smul, mul_one, ofX, fnY]
    rfl
  rw [e, CoordinateRing.norm_smul_basis]
  simp [short, cub]

theorem nonsing {P : Pt a b} {x y : K} (h : IsAff P x y) (hy : y = 0) : 3 * x ^ 2 + a ≠ 0 := by
  obtain ⟨h, -⟩ := h
  rw [nonsingular_iff'] at h
  intro h2
  rcases h.2 with h | h <;> apply h <;> simp only [short]
  · linear_combination -h2
  · linear_combination 2 * hy

theorem cub_factor {x : K} (h : x ^ 3 + a * x + b = 0) :
    cub a b = (X - C x) * (X ^ 2 + C x * X + C (x ^ 2 + a)) := by
  have := congrArg C h
  simp only [map_add, map_mul, map_pow, map_zero] at this ⊢
  rw [cub]; linear_combination this

theorem rootMultiplicity_eq_of {p r : K[X]} {c : K} {n : ℕ} (e : p = (X - C c) ^ n * r) (hr : r.eval c ≠ 0) :
    p.rootMultiplicity c = n := by
  have r0 : r ≠ 0 := by rintro rfl; simp at hr
  rw [e, rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero c)) r0), rootMultiplicity_X_sub_C_pow,
    rootMultiplicity_eq_zero hr, add_zero]

/-- `ν` is the order of vanishing at the point `Q`. -/
structure IsPlaceAt (Q : Pt a b) (ν : RatFn a b → ℤ) : Prop where
  ord : IsOrd K ν
  inf : Q = 0 → ν (ratX a b) = -2
  aff : ∀ x₀ y₀, IsAff Q x₀ y₀ → (y₀ = 0 → ν (ratX a b - algebraMap K _ x₀) = 2) ∧
    (y₀ ≠ 0 → ν (ratX a b - algebraMap K _ x₀) = 1) ∧ 0 < ν (ratY a b - algebraMap K _ y₀)

theorem ord_eq_of_fn {ν ν' : RatFn a b → ℤ} (h : IsOrd K ν) (h' : IsOrd K ν')
    (e : ∀ f : Fn a b, f ≠ 0 → ν (toRat a b f) = ν' (toRat a b f)) {z : RatFn a b} (hz : z ≠ 0) : ν z = ν' z := by
  obtain ⟨f, g, hg, rfl⟩ := IsFractionRing.div_surjective (A := Fn a b) z
  have g0 := nonZeroDivisors.ne_zero hg
  have f0 : f ≠ 0 := by rintro rfl; simp at hz
  have f1 := (map_ne_zero_iff _ (toRat_injective (a := a) (b := b))).2 f0
  have g1 := (map_ne_zero_iff _ (toRat_injective (a := a) (b := b))).2 g0
  rw [h.div f1 g1, h'.div f1 g1, e f f0, e g g0]

/-! ## The point at infinity -/

theorem ord_aeval_inf {ν : RatFn a b → ℤ} (h : IsOrd K ν) (hx : ν (ratX a b) = -2) {p : K[X]} (hp : p ≠ 0) :
    ν (aeval (ratX a b) p) = -2 * p.natDegree := by
  rw [(h.aeval_of_neg ratX_ne_zero (by omega) hp).2, hx, mul_comm]

theorem ord_y_inf {ν : RatFn a b → ℤ} (h : IsOrd K ν) (hx : ν (ratX a b) = -2) : ν (ratY a b) = -3 := by
  have := h.pow (ratY_ne_zero (a := a) (b := b)) 2
  rw [ratY_sq', ord_aeval_inf h hx cub_ne_zero, natDegree_cub] at this
  push_cast at this
  omega

theorem unique_inf {ν ν' : RatFn a b → ℤ} (h : IsOrd K ν) (h' : IsOrd K ν') (hx : ν (ratX a b) = -2)
    (hx' : ν' (ratX a b) = -2) {z : RatFn a b} (hz : z ≠ 0) : ν z = ν' z := by
  refine ord_eq_of_fn h h' (fun f hf => ?_) hz
  obtain ⟨p, q, rfl⟩ := exists_parts_fn f
  rw [toRat_rep]
  by_cases hq : q = 0
  · subst hq
    have hp : p ≠ 0 := by rintro rfl; simp at hf
    rw [map_zero, zero_mul, add_zero, ord_aeval_inf h hx hp, ord_aeval_inf h' hx' hp]
  have q0 := mul_ne_zero (aevalX_ne (a := a) (b := b) hq) ratY_ne_zero
  have e := h.mul (aevalX_ne (a := a) (b := b) hq) ratY_ne_zero
  have e' := h'.mul (aevalX_ne (a := a) (b := b) hq) ratY_ne_zero
  rw [ord_aeval_inf h hx hq, ord_y_inf h hx] at e
  rw [ord_aeval_inf h' hx' hq, ord_y_inf h' hx'] at e'
  by_cases hp : p = 0
  · subst hp; rw [map_zero, zero_add, e, e']
  have d := ord_aeval_inf h hx hp
  have d' := ord_aeval_inf h' hx' hp
  rcases lt_or_gt_of_ne (show -2 * (p.natDegree : ℤ) ≠ -2 * q.natDegree + -3 by omega) with l | l
  · rw [(h.add_of_lt (aevalX_ne hp) (.inr (by omega))).2, (h'.add_of_lt (aevalX_ne hp) (.inr (by omega))).2, d, d']
  · rw [add_comm, (h.add_of_lt q0 (.inr (by omega))).2, (h'.add_of_lt q0 (.inr (by omega))).2, e, e']

theorem exists_inf : ∃ ν : RatFn a b → ℤ, IsOrd K ν ∧ ν (ratX a b) = -2 := by
  obtain ⟨ν, h, e⟩ := exists_isOrd_extend (K := K) (F := RatFn a b) (fun f : Fn a b => -(pole f : ℤ))
    (fun {f g} hf hg => by
      rw [pole, map_mul, natDegree_mul (norm_ne_zero hf) (norm_ne_zero hg)]; simp only [pole]; push_cast; ring)
    (fun {f g} _ _ _ => by have := pole_add_le f g; omega)
    (fun {c} _ => by
      have : algebraMap K (Fn a b) c = ofX a b (C c) := rfl
      rw [this, pole_ofX]; simp)
  refine ⟨ν, h, ?_⟩
  have : fnX a b ≠ 0 := (map_ne_zero_iff _ ofX_injective).2 X_ne_zero
  rw [ratX, e _ this, pole_fnX]; rfl

/-! ## Finite points -/

theorem exists_ord_of_dec {R : Type*} [CommRing R] [IsDomain R] (ev : R →+* K) {t : R} (ht : t ≠ 0) (h0 : ev t = 0)
    (dec : ∀ f : R, f ≠ 0 → ∃ (n : ℕ) (g h : R), ev g ≠ 0 ∧ ev h ≠ 0 ∧ f * h = t ^ n * g) :
    ∃ ν₀ : R → ℤ, (∀ {f g : R}, f ≠ 0 → g ≠ 0 → ν₀ (f * g) = ν₀ f + ν₀ g) ∧
      (∀ {f g : R}, f ≠ 0 → g ≠ 0 → f + g ≠ 0 → min (ν₀ f) (ν₀ g) ≤ ν₀ (f + g)) ∧
      ∀ {f : R} {n : ℕ} {g h : R}, ev g ≠ 0 → ev h ≠ 0 → f * h = t ^ n * g → ν₀ f = n := by
  have le : ∀ {n m : ℕ} {g g' : R}, ev g ≠ 0 → t ^ n * g = t ^ m * g' → m ≤ n := fun {n m g g'} hg e => by
    by_contra l
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt (not_le.1 l)
    have : g = t * (t ^ d * g') := mul_left_cancel₀ (pow_ne_zero n ht) (by rw [e]; ring)
    exact hg (by rw [this, map_mul, h0, zero_mul])
  have dec' : ∀ f : R, ∃ (n : ℕ) (g h : R), f ≠ 0 → ev g ≠ 0 ∧ ev h ≠ 0 ∧ f * h = t ^ n * g := fun f => by
    by_cases hf : f = 0
    · exact ⟨0, 0, 0, fun h => absurd hf h⟩
    · obtain ⟨n, g, h, e⟩ := dec f hf
      exact ⟨n, g, h, fun _ => e⟩
  choose N G H spec using dec'
  have nz : ∀ {g : R}, ev g ≠ 0 → g ≠ 0 := fun hg r => hg (by rw [r, map_zero])
  have key : ∀ {f : R} {n : ℕ} {g h : R}, ev g ≠ 0 → ev h ≠ 0 → f * h = t ^ n * g → (N f : ℤ) = n :=
    fun {f n g h} hg hh e => by
      have hf : f ≠ 0 := by
        rintro rfl
        exact mul_ne_zero (pow_ne_zero n ht) (nz hg) (by rw [← e, zero_mul])
      obtain ⟨g₁, h₁, e₁⟩ := spec f hf
      have e₂ : t ^ n * (g * H f) = t ^ N f * (G f * h) := by linear_combination h * e₁ - H f * e
      have l₁ := le (by rw [map_mul]; exact mul_ne_zero hg h₁) e₂
      have l₂ := le (by rw [map_mul]; exact mul_ne_zero g₁ hh) e₂.symm
      omega
  have half : ∀ {f g : R}, f ≠ 0 → g ≠ 0 → f + g ≠ 0 → N f ≤ N g → (N f : ℤ) ≤ N (f + g) :=
    fun {f g} hf hg hs l => by
      obtain ⟨g₁, h₁, e₁⟩ := spec f hf
      obtain ⟨g₂, h₂, e₂⟩ := spec g hg
      obtain ⟨g₃, h₃, e₃⟩ := spec _ hs
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le l
      rw [hd] at e₂
      have e : t ^ N (f + g) * (G (f + g) * H f * H g)
          = t ^ N f * (H (f + g) * (G f * H g + t ^ d * G g * H f)) := by
        linear_combination H (f + g) * H g * e₁ + H (f + g) * H f * e₂ - H f * H g * e₃
      exact_mod_cast le (by simp [g₃, h₁, h₂]) e
  refine ⟨fun f => N f, fun {f g} hf hg => ?_, fun {f g} hf hg hs => ?_, key⟩
  · obtain ⟨g₁, h₁, e₁⟩ := spec f hf
    obtain ⟨g₂, h₂, e₂⟩ := spec g hg
    have := key (f := f * g) (n := N f + N g) (g := G f * G g) (h := H f * H g) (by simp [g₁, g₂]) (by simp [h₁, h₂])
      (by rw [pow_add]; linear_combination g * H g * e₁ + t ^ N f * G f * e₂)
    exact this.trans (Nat.cast_add _ _)
  · rcases le_total (N f) (N g) with l | l
    · exact (min_le_left _ _).trans (half hf hg hs l)
    · rw [add_comm] at hs ⊢
      exact (min_le_right _ _).trans (half hg hf hs l)

section Aff
variable {Q : Pt a b} {x₀ y₀ : K} (hQ : IsAff Q x₀ y₀)

theorem valueAt_rep (p q : K[X]) :
    valueAt hQ (ofX a b p + ofX a b q * fnY a b) = p.eval x₀ + q.eval x₀ * y₀ := by
  rw [map_add, map_mul, valueAt_ofX, valueAt_ofX, valueAt_fnY]

open Classical in
/-- A function with a simple zero at `(x₀, y₀)`. -/
noncomputable def unif (a b x₀ y₀ : K) : Fn a b := if y₀ = 0 then fnY a b else ofX a b (X - C x₀)

theorem unif_ne : unif a b x₀ y₀ ≠ 0 := by
  unfold unif
  split_ifs
  · exact fun h => ratY_ne_zero (a := a) (b := b) (by rw [ratY, h, map_zero])
  · exact (map_ne_zero_iff _ ofX_injective).2 (X_sub_C_ne_zero x₀)

theorem valueAt_unif : valueAt hQ (unif a b x₀ y₀) = 0 := by
  unfold unif
  split_ifs with h
  · rw [valueAt_fnY, h]
  · simp [valueAt_ofX]

theorem exists_step (h2 : (2 : K) ≠ 0) : ∃ h₀ : Fn a b, valueAt hQ h₀ ≠ 0 ∧
    (Algebra.norm K[X] h₀).rootMultiplicity x₀ + 1 = (Algebra.norm K[X] (unif a b x₀ y₀)).rootMultiplicity x₀ ∧
    ∀ f, valueAt hQ f = 0 → ∃ f₁, f * h₀ = unif a b x₀ y₀ * f₁ := by
  have he := hQ.eqn
  by_cases hy : y₀ = 0
  · have hu : unif a b x₀ y₀ = fnY a b := if_pos hy
    have hc := cub_factor (a := a) (b := b) (x := x₀) (by rw [← he, hy]; ring)
    set g : K[X] := X ^ 2 + C x₀ * X + C (x₀ ^ 2 + a) with hg
    have g0 : g.eval x₀ ≠ 0 := by
      have := nonsing hQ hy
      simp only [hg, eval_add, eval_mul, eval_pow, eval_X, eval_C]
      exact fun h => this (by linear_combination h)
    refine ⟨ofX a b g, by rwa [valueAt_ofX], ?_, fun f hf => ?_⟩
    · have n : Algebra.norm K[X] (fnY a b) = (X - C x₀) ^ 1 * -g := by
        have := norm_rep (a := a) (b := b) 0 1
        rw [map_zero, map_one, zero_add, one_mul, hc] at this
        rw [this]; ring
      rw [hu, rootMultiplicity_eq_of n (by simpa using g0), norm_ofX,
        rootMultiplicity_eq_zero (by simpa using g0)]
    · obtain ⟨p, q, rfl⟩ := exists_parts_fn f
      rw [valueAt_rep, hy, mul_zero, add_zero] at hf
      obtain ⟨p₁, rfl⟩ := dvd_iff_isRoot.2 hf
      refine ⟨fnY a b * ofX a b p₁ + ofX a b q * ofX a b g, ?_⟩
      have y2 := fnY_sq' (a := a) (b := b)
      rw [hc, map_mul] at y2
      rw [hu, map_mul]
      linear_combination -ofX a b p₁ * y2
  · have hu : unif a b x₀ y₀ = ofX a b (X - C x₀) := if_neg hy
    obtain ⟨l, hl⟩ : ∃ l : K, l * (2 * y₀) = 3 * x₀ ^ 2 + a + 1 := ⟨_, div_mul_cancel₀ _ (mul_ne_zero h2 hy)⟩
    set r : K[X] := C y₀ + C l * (X - C x₀) with hr
    have r0 : r.eval x₀ = y₀ := by simp [hr]
    refine ⟨ofX a b r + ofX a b 1 * fnY a b, ?_, ?_, fun f hf => ?_⟩
    · rw [valueAt_rep, r0, eval_one, one_mul, ← two_mul]; exact mul_ne_zero h2 hy
    · have n : Algebra.norm K[X] (ofX a b r + ofX a b 1 * fnY a b)
          = (X - C x₀) ^ 1 * (1 + (C l ^ 2 - 3 * C x₀) * (X - C x₀) - (X - C x₀) ^ 2) := by
        have e₁ := congrArg C he
        have e₂ := congrArg C hl
        simp only [map_add, map_mul, map_pow, map_ofNat, map_one] at e₁ e₂
        rw [norm_rep, hr, cub]
        linear_combination e₁ + (X - C x₀) * e₂
      rw [hu, rootMultiplicity_eq_of n (by simp), norm_ofX, rootMultiplicity_X_sub_C_pow]
    · obtain ⟨p, q, rfl⟩ := exists_parts_fn f
      rw [valueAt_rep] at hf
      obtain ⟨u, hu₁⟩ : X - C x₀ ∣ p * r + q * cub a b := dvd_iff_isRoot.2 (by
        simp only [IsRoot, eval_add, eval_mul, r0, cub, eval_pow, eval_X, eval_C]
        linear_combination y₀ * hf - q.eval x₀ * he)
      obtain ⟨v, hv₁⟩ : X - C x₀ ∣ p + q * r := dvd_iff_isRoot.2 (by
        simp only [IsRoot, eval_add, eval_mul, r0]; exact hf)
      refine ⟨ofX a b u + ofX a b v * fnY a b, ?_⟩
      have e₁ := congrArg (ofX a b) hu₁
      have e₂ := congrArg (ofX a b) hv₁
      rw [map_add, map_mul, map_mul, map_mul] at e₁
      rw [map_add, map_mul, map_mul] at e₂
      rw [hu, map_one]
      linear_combination e₁ + fnY a b * e₂ + ofX a b q * fnY_sq' (a := a) (b := b)

theorem exists_dec (h2 : (2 : K) ≠ 0) (f : Fn a b) (hf : f ≠ 0) : ∃ (n : ℕ) (g h : Fn a b),
    valueAt hQ g ≠ 0 ∧ valueAt hQ h ≠ 0 ∧ f * h = unif a b x₀ y₀ ^ n * g := by
  obtain ⟨h₀, v₀, m₀, step⟩ := exists_step hQ h2
  have h₀0 : h₀ ≠ 0 := fun r => v₀ (by rw [r, map_zero])
  induction hm : (Algebra.norm K[X] f).rootMultiplicity x₀ using Nat.strong_induction_on generalizing f with
  | _ m ih =>
  by_cases hv : valueAt hQ f = 0
  swap
  · exact ⟨0, f, 1, hv, by simp, by simp⟩
  obtain ⟨f₁, e⟩ := step f hv
  have f₁0 : f₁ ≠ 0 := by
    rintro rfl
    exact mul_ne_zero hf h₀0 (by rw [e, mul_zero])
  have e' := congrArg (fun u => (Algebra.norm K[X] u).rootMultiplicity x₀) e
  simp only [map_mul] at e'
  rw [rootMultiplicity_mul (mul_ne_zero (norm_ne_zero hf) (norm_ne_zero h₀0)),
    rootMultiplicity_mul (mul_ne_zero (norm_ne_zero unif_ne) (norm_ne_zero f₁0))] at e'
  obtain ⟨n, g, h, hg, hh, e₁⟩ := ih _ (by omega) f₁ f₁0 rfl
  refine ⟨n + 1, g, h₀ * h, hg, by rw [map_mul]; exact mul_ne_zero v₀ hh, ?_⟩
  rw [← mul_assoc, e, mul_assoc, e₁]; ring

theorem hasVal_toRat {ν : RatFn a b → ℤ} (h : IsOrd K ν) (hx : HasVal ν (ratX a b) x₀) (hy : HasVal ν (ratY a b) y₀)
    (f : Fn a b) : HasVal ν (toRat a b f) (valueAt hQ f) := by
  obtain ⟨p, q, rfl⟩ := exists_parts_fn f
  rw [toRat_rep, valueAt_rep]
  exact h.val_add (h.val_aeval hx p) (h.val_mul (h.val_aeval hx q) hy)

include hQ

theorem IsPlaceAt.pos {ν : RatFn a b → ℤ} (h : IsPlaceAt Q ν) : 0 < ν (ratX a b - algebraMap K _ x₀) := by
  obtain ⟨h₁, h₂, -⟩ := h.aff _ _ hQ
  by_cases hy : y₀ = 0
  · rw [h₁ hy]; norm_num
  · rw [h₂ hy]; norm_num

theorem IsPlaceAt.valX {ν : RatFn a b → ℤ} (h : IsPlaceAt Q ν) : HasVal ν (ratX a b) x₀ := .inr (h.pos hQ)

theorem IsPlaceAt.valY {ν : RatFn a b → ℤ} (h : IsPlaceAt Q ν) : HasVal ν (ratY a b) y₀ := .inr (h.aff _ _ hQ).2.2

theorem IsPlaceAt.val {ν : RatFn a b → ℤ} (h : IsPlaceAt Q ν) (f : Fn a b) :
    HasVal ν (toRat a b f) (valueAt hQ f) := hasVal_toRat hQ h.ord (h.valX hQ) (h.valY hQ) f

/-- At a point of order two, `x - x₀` vanishes twice as much as `y`. -/
theorem two_mul_ord_y {ν : RatFn a b → ℤ} (h : IsOrd K ν) (hx : HasVal ν (ratX a b) x₀) (hy : y₀ = 0) :
    2 * ν (ratY a b) = ν (ratX a b - algebraMap K _ x₀) := by
  have hc := cub_factor (a := a) (b := b) (x := x₀) (by rw [← hQ.eqn, hy]; ring)
  obtain ⟨g0, g1⟩ := h.val_ne (h.val_aeval hx (X ^ 2 + C x₀ * X + C (x₀ ^ 2 + a))) (by
    simp only [eval_add, eval_mul, eval_pow, eval_X, eval_C]
    exact fun r => nonsing hQ hy (by linear_combination r))
  have := h.pow (ratY_ne_zero (a := a) (b := b)) 2
  rw [ratY_sq', hc, map_mul, map_sub, aeval_X, aeval_C, h.mul (x_sub_ne _) g0, g1] at this
  push_cast at this
  omega

theorem IsPlaceAt.ord_unif {ν : RatFn a b → ℤ} (h : IsPlaceAt Q ν) : ν (toRat a b (unif a b x₀ y₀)) = 1 := by
  unfold unif
  split_ifs with hy
  · have := two_mul_ord_y hQ h.ord (h.valX hQ) hy
    rw [(h.aff _ _ hQ).1 hy] at this
    change ν (ratY a b) = 1
    omega
  · rw [toRat_ofX, map_sub, aeval_X, aeval_C, (h.aff _ _ hQ).2.1 hy]

theorem IsPlaceAt.ord_dec {ν : RatFn a b → ℤ} (h : IsPlaceAt Q ν) {f g k : Fn a b} {n : ℕ} (hg : valueAt hQ g ≠ 0)
    (hk : valueAt hQ k ≠ 0) (e : f * k = unif a b x₀ y₀ ^ n * g) : ν (toRat a b f) = n := by
  obtain ⟨g0, g1⟩ := h.ord.val_ne (h.val hQ g) hg
  obtain ⟨k0, k1⟩ := h.ord.val_ne (h.val hQ k) hk
  have t0 := (map_ne_zero_iff _ (toRat_injective (a := a) (b := b))).2 (unif_ne (x₀ := x₀) (y₀ := y₀))
  have e' := congrArg (toRat a b) e
  rw [map_mul, map_mul, map_pow] at e'
  have f0 : toRat a b f ≠ 0 := fun r => mul_ne_zero (pow_ne_zero n t0) g0 (by rw [← e', r, zero_mul])
  have := h.ord.mul f0 k0
  rw [e', h.ord.mul (pow_ne_zero n t0) g0, h.ord.pow t0, h.ord_unif hQ, g1, k1] at this
  omega

theorem exists_place_aff (h2 : (2 : K) ≠ 0) : ∃ ν, IsPlaceAt Q ν := by
  obtain ⟨ν₀, m, s, key⟩ := exists_ord_of_dec (valueAt hQ) unif_ne (valueAt_unif hQ) (exists_dec hQ h2)
  have unit : ∀ {g : Fn a b}, valueAt hQ g ≠ 0 → ν₀ g = 0 := fun {g} hg =>
    key (n := 0) (g := g) (h := 1) hg (by simp) (by simp)
  obtain ⟨ν, h, e⟩ := exists_isOrd_extend (K := K) (F := RatFn a b) ν₀ m s (fun {c} hc => unit (by
    have : algebraMap K (Fn a b) c = ofX a b (C c) := rfl
    rwa [this, valueAt_ofX, eval_C]))
  have pos : ∀ {f : Fn a b}, f ≠ 0 → valueAt hQ f = 0 → 0 < ν (toRat a b f) := fun {f} hf hv => by
    obtain ⟨n, g, k, hg, hk, e'⟩ := exists_dec hQ h2 f hf
    rw [e f hf, key hg hk e']
    refine Int.natCast_pos.2 (Nat.pos_of_ne_zero ?_)
    rintro rfl
    have := congrArg (valueAt hQ) e'
    rw [map_mul, hv, zero_mul, pow_zero, one_mul] at this
    exact hg this.symm
  have one : ν (toRat a b (unif a b x₀ y₀)) = 1 := by
    rw [e _ unif_ne, key (n := 1) (g := 1) (h := 1) (by simp) (by simp) (by simp)]; rfl
  have ex : ratX a b - algebraMap K _ x₀ = toRat a b (ofX a b (X - C x₀)) := by rw [toRat_ofX]; simp
  have px : 0 < ν (ratX a b - algebraMap K _ x₀) := by
    rw [ex]
    exact pos ((map_ne_zero_iff _ ofX_injective).2 (X_sub_C_ne_zero x₀)) (by simp [valueAt_ofX])
  refine ⟨ν, h, fun r => absurd r hQ.ne_zero, fun x₁ y₁ h₁ => ?_⟩
  obtain ⟨rfl, rfl⟩ := hQ.unique h₁
  refine ⟨fun hy => ?_, fun hy => ?_, ?_⟩
  · rw [← two_mul_ord_y hQ h (.inr px) hy]
    rw [unif, if_pos hy] at one
    rw [ratY, one]; rfl
  · rw [unif, if_neg hy] at one
    rw [ex, one]
  · rw [y_sub_eq]
    exact pos (fun r => one_ne_zero (eq_zero_of_parts r).2) (by rw [valueAt_rep]; simp)

end Aff

theorem exists_place (h2 : (2 : K) ≠ 0) (Q : Pt a b) : ∃ ν, IsPlaceAt Q ν := by
  by_cases h : Q = 0
  · obtain ⟨ν, hν, e⟩ := exists_inf (a := a) (b := b)
    exact ⟨ν, hν, fun _ => e, fun _ _ r => absurd h r.ne_zero⟩
  · obtain ⟨x, y, hQ⟩ := exists_isAff h
    exact exists_place_aff hQ h2

theorem IsPlaceAt.unique (h2 : (2 : K) ≠ 0) {Q : Pt a b} {ν ν' : RatFn a b → ℤ} (h : IsPlaceAt Q ν)
    (h' : IsPlaceAt Q ν') {z : RatFn a b} (hz : z ≠ 0) : ν z = ν' z := by
  by_cases hQ : Q = 0
  · exact unique_inf h.ord h'.ord (h.inf hQ) (h'.inf hQ) hz
  obtain ⟨x, y, hQ⟩ := exists_isAff hQ
  refine ord_eq_of_fn h.ord h'.ord (fun f hf => ?_) hz
  obtain ⟨n, g, k, hg, hk, e⟩ := exists_dec hQ h2 f hf
  rw [h.ord_dec hQ hg hk e, h'.ord_dec hQ hg hk e]

end NistP.LowerBound
