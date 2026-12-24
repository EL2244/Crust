import NistP.Formulas.LowerBound.Grades

/-!
# Homogeneous programs for a doubling, at every scale

The lower bounds of `NistP.Formulas.LowerBound.Homogeneous` hold for the targets `u² X', u³ N', u⁴ L', u N Z` with any
polynomial `u ≠ 0` in the free variables `X, N, L, Z`: a program whose factors are homogeneous for the weights
`2, 3, 4, 1` needs eight multiplications over any denominator, and seven without the denominator.

**The proof.** The part of highest weight can stand for `u`; a constant `u` is the case of `Homogeneous`. Let `u` have weight
`w ≥ 1`. Among the nonzero values that one of the irreducible `X', N', L'` divides, one of least weight `d` is no product. So at
least two products have weight `d`, and for any `θ` from 5 to `(d + 1) / 2` two more have weights from `θ` to `d - 1`. The first
product has weight at most 8, and below 8 unless `L` divides all later values. Three products lie below `u² X'`, since
`u N Z` has half its weight and is no sum of products of inputs. With the weights of the three targets this gives eight, but for
the case in which the least value that `L'` divides has the weight of `u² X'` and this weight holds two products. Their span
holds the factor of `u³ N'` that `N'` divides and both factors of `u⁴ L'`; then `L' = c X'² + p N'`, which fails at
`X = 2, N = 8, L = 16`.

**Not covered.** A fixed `a` or curve, further inputs, division, factors of mixed weight.
-/
namespace NistP.LowerBound

open MvPolynomial

variable {K : Type*} [Field K]

local notation "x" => (X 0 : B _)
local notation "n" => (X 1 : B _)
local notation "l" => (X 2 : B _)
local notation "z" => (X 3 : B _)

theorem prime_incl {f : A K} (hf : Irreducible f) : Prime (incl f) := by
  let e : B K ≃ₐ[K] Polynomial (A K) := (renameEquiv K finSuccEquivLast).trans (optionEquivLeft K (Fin 3))
  have he : ∀ i : Fin 3, e (X i.castSucc) = Polynomial.C (X i) := fun i => by
    simp [e, optionEquivLeft_X_some]
  have : (e : B K →ₐ[K] Polynomial (A K)).comp incl = Polynomial.CAlgHom := by
    ext1 i
    fin_cases i
    · simpa [incl] using he 0
    · simpa [incl] using he 1
    · simpa [incl] using he 2
  have h : e (incl f) = Polynomial.C f := congrArg (· f) this
  exact (MulEquiv.prime_iff e.toMulEquiv).1 (h ▸ Polynomial.prime_C_iff.2 hf.prime :  Prime (e (incl f)))

theorem prime_targets (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) :
    Prime (dblX x n l : B K) ∧ Prime (dblN x n l : B K) ∧ Prime (dblL x n l : B K) :=
  ⟨by simpa [incl, dblX, map_ofNat] using prime_incl (irreducible_dblX h2),
    by simpa [incl, dblN, map_ofNat] using prime_incl (irreducible_dblN h2 h3),
    by simpa [incl, dblL, dblN, map_ofNat] using prime_incl (irreducible_dblL h3)⟩

/-- Let `b g = v³ N'`, where `N'` does not divide `g` and `g` does not divide `v`. Then `v⁴ L'` is no product of two
combinations of `v² X'` and `b`, if `X'` and `N'` vanish at a point at which `L'` does not. -/
private theorem pencil {X' N' L' v b g : B K} (iN : Irreducible N') (ev : B K →+* K) (evX : ev X' = 0) (evN : ev N' = 0)
    (evL : ev L' ≠ 0) (v0 : v ≠ 0) (e : b * g = v ^ 3 * N') (hN : ¬N' ∣ g) (hv : ¬g ∣ v) {s t s' t' : K}
    (e' : (s • (v ^ 2 * X') + t • b) * (s' • (v ^ 2 * X') + t' • b) = v ^ 4 * L') : False := by
  obtain ⟨g, v, d, rel, rfl, rfl⟩ := UniqueFactorizationMonoid.exists_reduced_factors' g v v0
  have g0 : g ≠ 0 := by rintro rfl; exact hN (by simp)
  have gu : ¬IsUnit g := fun hu => hv (mul_dvd_mul_left d hu.dvd)
  have rel' : IsRelPrime g (v * N') :=
    rel.mul_right (iN.isRelPrime_iff_not_dvd.2 fun hd => hN (hd.mul_left d)).symm
  have e₁ : (C s * X' * g + C t * (v * N')) * (C s' * X' * g + C t' * (v * N')) = L' * g ^ 2 := by
    refine mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 4 v0) (pow_ne_zero 2 (left_ne_zero_of_mul v0))) ?_
    simp only [smul_eq_C_mul] at e'
    linear_combination (d * g) ^ 2 * e' - (C s * C t' * (d * v) ^ 2 * X' * (d * g)
      + C t * C s' * (d * v) ^ 2 * X' * (d * g) + C t * C t' * (b * (d * g) + (d * v) ^ 3 * N')) * e
  clear e e'
  have unit : ∀ {c : K} {p : B K}, c ≠ 0 → g ∣ C c * p → g ∣ p := fun hc hd =>
    ((hc.isUnit.map C).dvd_mul_left).1 hd
  wlog ht : t' = 0 generalizing s t s' t'
  · refine this (s := s') (t := t') (s' := s) (t' := t) (by rw [mul_comm, e₁]) ?_
    by_contra ht'
    exact gu ((rel'.pow_right : IsRelPrime g ((v * N') ^ 2)) dvd_rfl (unit (mul_ne_zero ht' ht)
      ⟨L' * g - C s * C s' * X' ^ 2 * g - (C s * C t' + C t * C s') * X' * (v * N'),
        by rw [map_mul]; linear_combination e₁⟩))
  subst ht
  have e₂ : (C s * X' * g + C t * (v * N')) * (C s' * X') = L' * g :=
    mul_right_cancel₀ g0 (by rw [map_zero] at e₁; linear_combination e₁)
  by_cases ht : t * s' = 0
  · have e₃ : C s * C s' * X' ^ 2 = L' := mul_right_cancel₀ g0 (by
      have : (C t * C s' : B K) = 0 := by rw [← map_mul, ht, map_zero]
      linear_combination e₂ - v * N' * X' * this)
    exact evL (by rw [← e₃]; simp [evX])
  obtain ⟨q, hq⟩ : g ∣ X' := rel'.dvd_of_dvd_mul_left (unit ht
    ⟨L' - C s * C s' * X' ^ 2, by rw [map_mul]; linear_combination e₂⟩)
  have e₃ : (C s * X' * g + C t * (v * N')) * (C s' * q) = L' :=
    mul_right_cancel₀ g0 (by rw [← e₂, hq]; ring)
  exact evL (by rw [← e₃]; simp [evX, evN])

section Low
variable {k : ℕ} {I W : ℕ → Submodule K (B K)} (G : Grades I W k) (hI : ∀ e, 4 < e → I e = ⊥)
  (hI' : ∀ e, e ≠ 0 → I e ≤ Submodule.span K (X '' {i | jacWeight i = e}))
include G

theorem eq_of_below {d e : ℕ} (h0 : below I W d = 0) (he : e < d) : W e = I e :=
  G.eq_of_gain (by have := below_add (I := I) (W := W) he; omega)

include hI hI'

/-- Without a product of weight below eight all values of weight four or more vanish at `L = 0`. -/
theorem killL_of_below (h0 : below I W 8 = 0) (d : ℕ) :
    4 ≤ d → W d ≤ LinearMap.ker (aeval ![x, n, 0, z] : B K →ₐ[K] B K).toLinearMap := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro hd
    by_cases e8 : d < 8
    · rw [eq_of_below G h0 e8]
      refine (hI' d (by omega)).trans (Submodule.span_le.2 ?_)
      rintro _ ⟨i, hi, rfl⟩
      fin_cases i <;> simp [jacWeight] at hi ⊢ <;> omega
    refine G.le_of (hI d (by omega) ▸ bot_le) fun i j hi hj e f hf g hg _ => ?_
    change aeval _ _ = 0
    rw [map_mul]
    rcases le_or_gt 4 i with h4 | h4
    · exact mul_eq_zero_of_left (ih i (by omega) h4 hf) _
    · exact mul_eq_zero_of_right _ (ih j (by omega) (by omega) hg)

/-- `v N Z` is no sum of products of inputs if `v` is not constant. -/
theorem below_pos_of_Z {v : B K} {w : ℕ} (v0 : v ≠ 0) (hv : IsWeightedHomogeneous jacWeight v w) (hw : 1 ≤ w)
    (mZ : v * (n * z) ∈ W (w + 4)) : 1 ≤ below I W (w + 4) := by
  by_contra hc
  have h0 : below I W (w + 4) = 0 := by omega
  have low : ∀ {J : Submodule K (B K)} {i f}, i ≠ 0 → i < w + 4 → f ∈ W i → (∀ m, jacWeight m = i → X m ∈ J) → f ∈ J :=
    fun {J i f} hi hl hf H => by
      rw [eq_of_below G h0 hl] at hf
      refine (hI' i hi).trans (Submodule.span_le.2 ?_) hf
      rintro _ ⟨m, hm, rfl⟩
      exact H m hm
  have Z0 : v * (n * z) ≠ 0 := mul_ne_zero v0 (mul_ne_zero (X_ne_zero _) (X_ne_zero _))
  rcases hw.eq_or_lt with rfl | hw
  · let ψ : B K →ₐ[K] B K := aeval ![0, n, 0, z]
    have kill : ψ (v * (n * z)) = 0 := by
      refine G.le_of (J := LinearMap.ker ψ.toLinearMap) (hI (1 + 4) (by omega) ▸ bot_le)
        (fun i j hi hj e f hf g hg _ => ?_) mZ
      change ψ _ = 0
      rw [map_mul]
      have ev : ∀ {i f}, i ≠ 0 → i < 1 + 4 → i % 2 = 0 → f ∈ W i → ψ f = 0 := fun {i f} hi hl h2 hf =>
        low (J := LinearMap.ker ψ.toLinearMap) hi hl hf fun m hm => by
          fin_cases m <;> simp [jacWeight, ψ] at hm ⊢ <;> omega
      by_cases h2 : i % 2 = 0
      · exact mul_eq_zero_of_left (ev hi (by omega) h2 hf) _
      · exact mul_eq_zero_of_right _ (ev hj (by omega) (by omega) hg)
    have fix : ψ v = v := by
      clear v0 mZ Z0 kill
      induction hv using IsWeightedHomogeneous.induction_on with
      | zero => simp
      | add p q _ _ hp hq => rw [map_add, hp, hq]
      | monomial s c hs =>
        rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_four] at hs
        simp only [jacWeight, smul_eq_mul, Matrix.cons_val] at hs
        rw [aeval_monomial, monomial_eq, Finsupp.prod_fintype _ _ (by simp), Finsupp.prod_fintype _ _ (by simp),
          Fin.prod_univ_four, Fin.prod_univ_four, show s 0 = 0 by omega, show s 2 = 0 by omega]
        simp
    rw [map_mul, fix] at kill
    exact Z0 (by simpa [ψ] using kill)
  · let φ : B K →ₐ[K] B K := aeval ![x, n, l, 0]
    have fix : φ (v * (n * z)) = v * (n * z) := by
      refine G.le_of (J := LinearMap.eqLocus φ.toLinearMap LinearMap.id) (hI (w + 4) (by omega) ▸ bot_le)
        (fun i j hi hj e f hf g hg _ => ?_) mZ
      change φ _ = _
      have big : ∀ {i f}, 4 < i → i < w + 4 → f ∈ W i → f = 0 := fun {i f} h4 hl hf => by
        rwa [eq_of_below G h0 hl, hI i h4] at hf
      by_cases h4 : 4 < i
      · simp [big h4 (by omega) hf]
      by_cases h4' : 4 < j
      · simp [big h4' (by omega) hg]
      have ev : ∀ {i f}, 2 ≤ i → i < w + 4 → f ∈ W i → φ f = f := fun {i f} hi hl hf =>
        low (J := LinearMap.eqLocus φ.toLinearMap LinearMap.id) (by omega) hl hf fun m hm => by
          fin_cases m <;> simp [jacWeight, φ, LinearMap.mem_eqLocus] at hm ⊢ <;> omega
      rw [map_mul, ev (by omega) (by omega) hf, ev (by omega) (by omega) hg, LinearMap.id_apply]
    exact Z0 (by rw [← fix]; simp [φ])

end Low

variable (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0)
include h2 h3

private theorem le_below {k w : ℕ} {I W : ℕ → Submodule K (B K)} (G : Grades I W k) (hI : ∀ e, 4 < e → I e = ⊥)
    (hI' : ∀ e, e ≠ 0 → I e ≤ Submodule.span K (X '' {i | jacWeight i = e}))
    (hom : ∀ {d t}, t ∈ W d → IsWeightedHomogeneous jacWeight t d) {v : B K}
    (v0 : v ≠ 0) (hv : IsWeightedHomogeneous jacWeight v w) (hw : 1 ≤ w)
    (mX : v ^ 2 * dblX x n l ∈ W (2 * w + 8)) (mN : v ^ 3 * dblN x n l ∈ W (3 * w + 12))
    (mL : v ^ 4 * dblL x n l ∈ W (4 * w + 16)) :
    7 ≤ below I W (4 * w + 16 + 1) ∧ (v * (n * z) ∈ W (w + 4) → 8 ≤ below I W (4 * w + 16 + 1)) := by
  have hw0 : ∀ i, jacWeight i ≠ 0 := by decide
  obtain ⟨dX, dN, dL⟩ := homogeneous_targets (isWeightedHomogeneous_X K jacWeight 0)
    (isWeightedHomogeneous_X K _ 1) (isWeightedHomogeneous_X K _ 2)
  obtain ⟨iX, iN, iL⟩ := prime_targets h2 h3
  have X0 := mul_ne_zero (pow_ne_zero 2 v0) iX.ne_zero
  have N0 := mul_ne_zero (pow_ne_zero 3 v0) iN.ne_zero
  have L0 := mul_ne_zero (pow_ne_zero 4 v0) iL.ne_zero
  have zero := killL_of_below G hI hI'
  have oX : aeval ![x, n, 0, z] (dblX x n l : B K) ≠ (0 : B K) := fun e => by
    simpa [dblX, map_ofNat, h2] using congrArg (eval ![1, 1, 0, 0]) e
  have oL : aeval ![x, n, 0, z] (dblL x n l : B K) ≠ (0 : B K) := fun e => by
    simpa [dblL, map_ofNat, h3] using congrArg (eval ![1, 1, 0, 0]) e
  obtain ⟨d₁, hd₁, ⟨t₁, m₁, z₁, v₁, p₁⟩, -⟩ := Grades.exists_least iX mX X0 (dvd_mul_left _ _)
  obtain ⟨d₂, hd₂, ⟨t₂, m₂, z₂, v₂, p₂⟩, min₂⟩ := Grades.exists_least iN mN N0 (dvd_mul_left _ _)
  obtain ⟨d₃, hd₃, ⟨t₃, m₃, z₃, v₃, p₃⟩, min₃⟩ := Grades.exists_least iL mL L0 (dvd_mul_left _ _)
  have w₁ := weight_le_of_dvd dX (hom m₁) z₁ v₁
  have w₂ := weight_le_of_dvd dN (hom m₂) z₂ v₂
  have w₃ := weight_le_of_dvd dL (hom m₃) z₃ v₃
  have two : ∀ {d t}, 4 < d → t ∈ W d → t ≠ 0 → ¬IsProd W d t → 2 ≤ gain I W d := fun hd m z' p => by
    by_contra hc
    exact p (G.isProd_of_gain (hI _ hd) (by omega) m z')
  have more : ∀ θ {d t}, 4 < θ → 2 * θ ≤ d + 1 → t ∈ W d → t ≠ 0 → ¬IsProd W d t →
      below I W θ + 2 ≤ below I W d := fun θ d t hθ hd m z' p => by
    by_contra hc
    exact p (G.isProd_of_below (θ := θ) (fun e he => hI e (by omega)) hd (by omega) (by omega) m z')
  have g₁ := two (by omega) m₁ z₁ p₁
  have g₂ := two (by omega) m₂ z₂ p₂
  have g₃ := two (by omega) m₃ z₃ p₃
  have nine : 1 ≤ below I W 9 := G.first hI (by omega) m₁ z₁
  have b₁ : 9 ≤ d₁ → 2 ≤ below I W d₁ := fun h9 => le_of_add_le_right (more 5 (by omega) (by omega) m₁ z₁ p₁)
  have b₁' : 1 ≤ below I W d₁ := by
    by_contra hc
    obtain rfl : d₁ = 8 := by omega
    obtain ⟨c, hc0, rfl⟩ := eq_smul_of_dvd hw0 dX (hom m₁) z₁ v₁
    simpa [hc0, oX] using zero (by omega) 8 (by omega) m₁
  have b₂ : 2 ≤ below I W d₂ := le_of_add_le_right (more 5 (by omega) (by omega) m₂ z₂ p₂)
  have b₃ : 3 ≤ below I W d₃ := by
    by_cases h16 : d₃ = 16
    swap
    · have := more 9 (by omega) (by omega) m₃ z₃ p₃
      omega
    have := more 8 (by omega) (by omega) m₃ z₃ p₃
    by_contra hc
    subst h16
    obtain ⟨c, hc0, rfl⟩ := eq_smul_of_dvd hw0 dL (hom m₃) z₃ v₃
    simpa [hc0, oL] using zero (by omega) 16 (by omega) m₃
  have ga := G.gain_pos (hI _ (by omega)) mX X0
  have gb := G.gain_pos (hI _ (by omega)) mN N0
  have gc := G.gain_pos (hI _ (by omega)) mL L0
  have ab := below_add (I := I) (W := W) (show 2 * w + 8 < 3 * w + 12 by omega)
  have bc := below_add (I := I) (W := W) (show 3 * w + 12 < 4 * w + 16 by omega)
  have b₅ : 4 ≤ below I W (2 * w + 8) + gain I W (2 * w + 8) := by
    rcases hd₁.lt_or_eq with hl | rfl
    · have := below_add (I := I) (W := W) hl
      omega
    · omega
  have rest : 2 * w + 8 < d₃ → below I W (2 * w + 8) + gain I W (2 * w + 8) + 4 ≤ below I W (4 * w + 16) +
      gain I W (4 * w + 16) ∨ (d₃ = 3 * w + 12 ∧ below I W (3 * w + 12) + 3 ≤ below I W (4 * w + 16) +
      gain I W (4 * w + 16)) ∨ below I W (3 * w + 12) + gain I W (3 * w + 12) + 2 ≤ below I W (4 * w + 16) +
      gain I W (4 * w + 16) := fun hl => by
    rcases lt_trichotomy d₃ (3 * w + 12) with hl' | rfl | hl'
    · have := below_add₂ (I := I) (W := W) le_rfl hl hl'
      omega
    · omega
    · rcases hd₃.lt_or_eq with hl'' | rfl
      · have := below_add₂ (I := I) (W := W) le_rfl hl' hl''
        omega
      · omega
  rw [below_succ]
  refine ⟨?_, fun mZ => ?_⟩
  · rcases lt_trichotomy d₃ (2 * w + 8) with hl | rfl | hl
    · have := below_add (I := I) (W := W) hl
      omega
    · omega
    · have := rest hl
      omega
  have b₄ : 3 ≤ below I W (2 * w + 8) := by
    rcases hd₁.lt_or_eq with hl | rfl
    · have := below_add (I := I) (W := W) hl
      omega
    have := more (w + 4) (by omega) (by omega) m₁ z₁ p₁
    have := below_pos_of_Z G hI hI' v0 hv hw mZ
    omega
  by_contra hc
  rcases lt_trichotomy d₃ (2 * w + 8) with hl | rfl | hl
  · have := below_add (I := I) (W := W) hl
    omega
  · have a₂ : 2 * w + 8 ≤ d₂ := by
      by_contra hl
      have := below_add (I := I) (W := W) (not_le.1 hl)
      omega
    have split : ∀ {T y : B K} {d}, Prime T → T ∣ y → IsProd W d y →
        ∃ i j, j ≠ 0 ∧ i + j = d ∧ ∃ f ∈ W i, ∃ g ∈ W j, y = f * g ∧ T ∣ f := by
      rintro T _ d hT hd ⟨i, j, hi, hj, e, f, hf, g, hg, rfl⟩
      rcases hT.dvd_or_dvd hd with hd | hd
      exacts [⟨i, j, hj, e, f, hf, g, hg, rfl, hd⟩, ⟨j, i, hi, by omega, g, hg, f, hf, mul_comm .., hd⟩]
    obtain ⟨i, j, j0, e, b, hb, g, hg, eb, vb⟩ := split iN (dvd_mul_left _ _)
      (G.isProd_of_gain (hI _ (by omega)) (by omega) mN N0)
    have b0 : b ≠ 0 := left_ne_zero_of_mul (eb ▸ N0)
    have g0 : g ≠ 0 := right_ne_zero_of_mul (eb ▸ N0)
    obtain rfl : i = 2 * w + 8 := by
      by_contra hi
      have : d₂ ≤ i := not_lt.1 fun hl => b0 (min₂ i hl b hb vb)
      have := G.gain_pos (hI _ (by omega)) hb b0
      have := below_add₂ (I := I) (W := W) le_rfl (show 2 * w + 8 < i by omega) (show i < 3 * w + 12 by omega)
      omega
    have ng : ¬dblN x n l ∣ g := fun hd => g0 (min₂ j (by omega) g hg hd)
    obtain ⟨i', j', j0', e', c, hc', q, hq, ec, vc⟩ := split iL (dvd_mul_left _ _)
      (G.isProd_of_gain (hI _ (by omega)) (by omega) mL L0)
    have c0 : c ≠ 0 := left_ne_zero_of_mul (ec ▸ L0)
    have q0 : q ≠ 0 := right_ne_zero_of_mul (ec ▸ L0)
    have hi' : 2 * w + 8 ≤ i' := not_lt.1 fun hl => c0 (min₃ i' hl c hc' vc)
    have gi := G.gain_pos (hI _ (by omega)) hc' c0
    by_cases eb' : i' = 3 * w + 12
    · subst eb'
      obtain ⟨κ, rfl⟩ := G.exists_smul (hI _ (by omega)) (by omega) mN N0 hc'
      have : dblL x n l ∣ (κ • dblN x n l) * q :=
        ⟨v, mul_left_cancel₀ (pow_ne_zero 3 v0) (by
          simp only [smul_eq_C_mul] at ec ⊢
          linear_combination -ec)⟩
      rcases iL.dvd_or_dvd this with hd | hd
      · have := weight_le_of_dvd dL (smul_eq_C_mul (dblN x n l : B K) κ ▸ dN.C_mul κ)
          (smul_ne_zero (left_ne_zero_of_smul c0) iN.ne_zero) hd
        omega
      · exact q0 (min₃ j' (by omega) q hq hd)
    obtain rfl : i' = 2 * w + 8 := by
      by_contra hi
      rcases lt_or_gt_of_ne eb' with hl | hl
      · have := below_add₂ (I := I) (W := W) le_rfl (show 2 * w + 8 < i' by omega) hl
        omega
      · have := below_add₂ (I := I) (W := W) le_rfl hl (show i' < 4 * w + 16 by omega)
        omega
    obtain rfl : j' = 2 * w + 8 := by omega
    have pair := fun t ht => G.exists_pair (t := t) (hI _ (by omega)) (by omega) mX hb X0 (fun κ eκ => by
      have : dblN x n l ∣ (κ • dblX x n l) * g :=
        ⟨v, mul_left_cancel₀ (pow_ne_zero 2 v0) (by
          rw [← eκ] at eb
          simp only [smul_eq_C_mul] at eb ⊢
          linear_combination -eb)⟩
      have := weight_le_of_dvd dN (smul_eq_C_mul (dblX x n l : B K) κ ▸ dX.C_mul κ)
        (smul_ne_zero (left_ne_zero_of_smul (eκ ▸ b0)) iX.ne_zero) ((iN.dvd_or_dvd this).resolve_right ng)
      omega) ht
    obtain ⟨s, t, rfl⟩ := pair c hc'
    obtain ⟨s', t', rfl⟩ := pair q hq
    refine pencil iN.irreducible (eval ![2, 8, 16, 0]) (by simp [dblX]; norm_num) (by simp [dblN]; norm_num) ?_
      v0 eb.symm ng (fun hd => by
        have := weight_le_of_dvd (hom hg) hv v0 hd
        omega) ec.symm
    have : eval ![2, 8, 16, 0] (dblL x n l : B K) = 2 ^ 14 := by simp [dblL, dblN]; norm_num
    exact this ▸ pow_ne_zero _ h2
  have rest := rest hl
  have three : 3 ≤ below I W 9 := by
    rcases hd₁.lt_or_eq with hl | rfl
    · have := below_add (I := I) (W := W) hl
      obtain rfl : d₁ = 8 := by omega
      have : below I W 9 = _ := below_succ (I := I) (W := W) 8
      omega
    · omega
  rcases hd₂.lt_or_eq with hl | rfl
  · have := below_add (I := I) (W := W) hl
    have := below_mono (I := I) (W := W) (show 9 ≤ d₂ by omega)
    omega
  · by_cases h1 : w = 1
    · omega
    have := more 9 (by omega) (by omega) m₂ z₂ p₂
    omega

variable {u : B K} (hu : u ≠ 0) {k : ℕ}
include hu

theorem homogeneous_bounds_scaled {V : Submodule K (B K)} (hV : HReach jacWeight k V) (hX : u ^ 2 * dblX x n l ∈ V)
    (hN : u ^ 3 * dblN x n l ∈ V) (hL : u ^ 4 * dblL x n l ∈ V) : 7 ≤ k ∧ (u * n * z ∈ V → 8 ≤ k) := by
  obtain ⟨v, w, v0, hv, top⟩ := hV.top hu
  obtain ⟨dX, dN, dL⟩ := homogeneous_targets (isWeightedHomogeneous_X K jacWeight 0)
    (isWeightedHomogeneous_X K _ 1) (isWeightedHomogeneous_X K _ 2)
  have dZ : IsWeightedHomogeneous jacWeight (n * z : B K) 4 :=
    (isWeightedHomogeneous_X K jacWeight 1).mul (isWeightedHomogeneous_X K jacWeight 3)
  replace hX := top _ _ _ dX hX
  replace hN := top _ _ _ dN hN
  replace hL := top _ _ _ dL hL
  suffices 7 ≤ k ∧ (v ^ 1 * (n * z) ∈ V → 8 ≤ k) from ⟨this.1, fun hZ =>
    this.2 (top _ _ _ dZ (by rwa [pow_one, ← mul_assoc]))⟩
  have hw0 : ∀ i, jacWeight i ≠ 0 := by decide
  rcases Nat.eq_zero_or_pos w with rfl | hw
  · obtain ⟨c, rfl⟩ := eq_C_of_weight_zero hw0 hv
    have := homogeneous_bounds h2 h3 hV (smul_of_C_pow v0 hX) (smul_of_C_pow v0 hN) (smul_of_C_pow v0 hL)
    exact ⟨this.1, fun hZ => this.2 (smul_of_C_pow v0 hZ)⟩
  have G := hV.grades hw0
  have hI : ∀ e, 4 < e → part jacWeight (inputs K (Fin 4)) e = ⊥ := fun e he =>
    part_inputs_eq_bot (by omega) fun i => by fin_cases i <;> simp [jacWeight] <;> omega
  have := le_below h2 h3 G hI (fun _ => part_inputs_le) (fun hm => hm.2) v0 hv hw ⟨hX, (hv.pow 2).mul dX⟩
    ⟨hN, (hv.pow 3).mul dN⟩ ⟨hL, (hv.pow 4).mul dL⟩
  exact ⟨this.1.trans (G.below_le _), fun hZ => (this.2 ⟨pow_one v ▸ hZ, hv.mul dZ⟩).trans (G.below_le _)⟩

/-- STATUS: Over any field of characteristic not 2 or 3, a division-free program in which every factor is homogeneous for
the weights 2, 3, 4, 1 of the free variables `X, N, L, Z` needs at least eight multiplications for
`u² X', u³ N', u⁴ L', u N Z`, for any polynomial `u ≠ 0` (eight are enough for `u = 1`, `isLeast_eight_homogeneous`). -/
theorem eight_le_homogeneous (h : k ∈ EnoughHomogeneous [u ^ 2 * dblX x n l, u ^ 3 * dblN x n l, u ^ 4 * dblL x n l,
    u * n * z]) : 8 ≤ k := by
  obtain ⟨W, hW, hm⟩ := h
  exact (homogeneous_bounds_scaled h2 h3 hu hW (hm _ (by simp)) (hm _ (by simp)) (hm _ (by simp))).2 (hm _ (by simp))

/-- STATUS: Among these homogeneous programs `u² X', u³ N', u⁴ L'` need at least seven multiplications, for any polynomial
`u ≠ 0` (seven are enough for `u = 1`, `isLeast_seven_homogeneous`). -/
theorem seven_le_homogeneous (h : k ∈ EnoughHomogeneous [u ^ 2 * dblX x n l, u ^ 3 * dblN x n l, u ^ 4 * dblL x n l]) :
    7 ≤ k := by
  obtain ⟨W, hW, hm⟩ := h
  exact (homogeneous_bounds_scaled h2 h3 hu hW (hm _ (by simp)) (hm _ (by simp)) (hm _ (by simp))).1

end NistP.LowerBound
