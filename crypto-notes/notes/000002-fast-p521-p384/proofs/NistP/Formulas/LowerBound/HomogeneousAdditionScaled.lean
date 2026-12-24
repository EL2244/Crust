import NistP.Formulas.LowerBound.HomogeneousAddition
import NistP.Formulas.LowerBound.Grades

/-!
# Homogeneous programs for an addition, at every scale

The lower bounds of `NistP.Formulas.LowerBound.HomogeneousAddition`, for programs in the sense of `HReach`, hold for the
targets `u² X', u³ N', u⁴ L'` and `(u³ N')²` with any polynomial `u ≠ 0` in `X, h, N, r`, that is over the old denominator times
`-2 h u`. The new denominator is not counted, nor need `u` be among the values.

**The proof.** The part of highest weight can stand for `u`; a constant `u` is the case of `HomogeneousAddition`. Among the
nonzero values that one of the irreducible `X', N', L'` divides, one of least weight `d` is no product. So at least two
products have weight `d`, and for any `θ` from 4 to `(d + 1) / 2`, two more have weights from `θ` to `d - 1`; the first product has
weight at most 6. With the weights of the three targets this gives eight, but for three cases that give seven. If `u` has
weight 2 or 3 and only two products lie below `u² X'`, put `N = r = 0` or `X = h = 0`. In the third, the least nonzero
value that `L'` divides has the weight of `u² X'`, which holds two products; their span holds the factor of `u³ N'` that `N'` divides and both factors of `u⁴ L'`; then
`L' = c X'² + p N'`, which fails at `X = -1, h = 2, N = r = 0`. The square of `u³ N'` has a weight above all these.

**Not covered.** A fixed `a` or curve, further inputs, division, factors of mixed weight.
-/
namespace NistP.LowerBound

open MvPolynomial

variable {K : Type*} [Field K]

local notation "x" => (X 0 : B _)
local notation "h" => (X 1 : B _)
local notation "n" => (X 2 : B _)
local notation "r" => (X 3 : B _)

/-- The substitution of `0` for the variables of weight three. -/
noncomputable def killOdd : B K →ₐ[K] B K := aeval ![x, h, 0, 0]

/-- The substitution of `0` for the variables of weight two. -/
noncomputable def killEven : B K →ₐ[K] B K := aeval ![0, 0, n, r]

theorem low_addWeight {f : B K} {d : ℕ} (hf : IsWeightedHomogeneous addWeight f d) :
    (d = 1 → f = 0) ∧ (d % 2 = 1 → killOdd f = 0) ∧ (d = 2 ∨ d = 4 → killOdd f = f ∧ killEven f = 0) ∧
      (d = 3 → killEven f = f) := by
  induction hf using IsWeightedHomogeneous.induction_on with
  | zero => simp
  | add p q _ _ hp hq =>
    exact ⟨fun e => by rw [hp.1 e, hq.1 e, add_zero], fun e => by rw [map_add, hp.2.1 e, hq.2.1 e, add_zero],
      fun e => by rw [map_add, map_add, (hp.2.2.1 e).1, (hq.2.2.1 e).1, (hp.2.2.1 e).2, (hq.2.2.1 e).2]; simp,
      fun e => by rw [map_add, hp.2.2.2 e, hq.2.2.2 e]⟩
  | monomial s c hs =>
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_four] at hs
    simp only [addWeight, smul_eq_mul, Matrix.cons_val] at hs
    have e₀ : monomial s c = C c * (x ^ s 0 * h ^ s 1 * n ^ s 2 * r ^ s 3) := by
      rw [monomial_eq, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_four]
    have e₁ : killOdd (monomial s c) = C c * (x ^ s 0 * h ^ s 1 * 0 ^ s 2 * 0 ^ s 3) := by
      rw [killOdd, aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_four]; rfl
    have e₂ : killEven (monomial s c) = C c * (0 ^ s 0 * 0 ^ s 1 * n ^ s 2 * r ^ s 3) := by
      rw [killEven, aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_four]; rfl
    refine ⟨fun _ => by omega, fun _ => ?_, fun _ => ⟨?_, ?_⟩, fun _ => ?_⟩
    · have : s 2 ≠ 0 ∨ s 3 ≠ 0 := by omega
      rcases this with this | this <;> simp [e₁, this]
    · rw [e₁, e₀, show s 2 = 0 by omega, show s 3 = 0 by omega]
      simp
    · have : s 0 ≠ 0 ∨ s 1 ≠ 0 := by omega
      rcases this with this | this <;> simp [e₂, this]
    · rw [e₂, e₀, show s 0 = 0 by omega, show s 1 = 0 by omega]
      simp

/-- Without a product of weight four all values of weight three or more vanish when the variables of weight three do. -/
theorem killOdd_of_gain {k : ℕ} {I W : ℕ → Submodule K (B K)} (G : Grades I W k) (hI : ∀ e, 3 < e → I e = ⊥)
    (hom : ∀ {d t}, t ∈ W d → IsWeightedHomogeneous addWeight t d) (h0 : gain I W 4 = 0) (d : ℕ) :
    3 ≤ d → W d ≤ LinearMap.ker killOdd.toLinearMap := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro hd
    by_cases e3 : d = 3
    · exact fun t ht => (low_addWeight (hom ht)).2.1 (by omega)
    by_cases e4 : d = 4
    · rw [e4, G.eq_of_gain h0, hI 4 (by omega)]
      exact bot_le
    refine G.le_of (hI d (by omega) ▸ bot_le) fun i j hi hj e f hf g hg _ => ?_
    change killOdd _ = 0
    rw [map_mul]
    rcases le_or_gt 3 i with h4 | h4
    · exact mul_eq_zero_of_left (ih i (by omega) h4 hf) _
    · exact mul_eq_zero_of_right _ (ih j (by omega) (by omega) hg)

variable (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0)
include h2 h3

/-- Let `b g = v³ N'`, where `N'` does not divide `g` and `g` does not divide `v`. Then `v⁴ L'` is no product of two
combinations of `v² X'` and `b`. -/
private theorem pencil {v b g : B K} (v0 : v ≠ 0) (e : b * g = v ^ 3 * addN x h n r) (hN : ¬addN x h n r ∣ g)
    (hv : ¬g ∣ v) {s t s' t' : K}
    (e' : (s • (v ^ 2 * addX x h r) + t • b) * (s' • (v ^ 2 * addX x h r) + t' • b) = v ^ 4 * addL x h n r) :
    False := by
  have iX := irreducible_addX (K := K) h2
  have iN := irreducible_addN (K := K) h2
  let ev : B K →+* K := eval ![-1, 2, 0, 0]
  have evX : ev (addX x h r) = 0 := by simp [ev, addX]
  have evN : ev (addN x h n r) = 0 := by simp [ev, addN]
  have evL : ev (addL x h n r) ≠ 0 := by
    have : ev (addL x h n r) = -2 ^ 8 := by simp [ev, addL, addN]; norm_num
    exact this ▸ neg_ne_zero.2 (pow_ne_zero _ h2)
  generalize (addX x h r : B K) = X' at *
  generalize (addN x h n r : B K) = N' at *
  generalize (addL x h n r : B K) = L' at *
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

private theorem eight_le_below {k w : ℕ} {I W : ℕ → Submodule K (B K)} (G : Grades I W k)
    (hI : ∀ e, 3 < e → I e = ⊥) (hom : ∀ {d t}, t ∈ W d → IsWeightedHomogeneous addWeight t d) {v : B K}
    (v0 : v ≠ 0) (hv : IsWeightedHomogeneous addWeight v w) (hw : 2 ≤ w)
    (mX : v ^ 2 * addX x h r ∈ W (2 * w + 6)) (mN : v ^ 3 * addN x h n r ∈ W (3 * w + 9))
    (mL : v ^ 4 * addL x h n r ∈ W (4 * w + 12)) : 8 ≤ below I W (4 * w + 12 + 1) := by
  have hw0 : ∀ i, addWeight i ≠ 0 := by decide
  obtain ⟨dX, dN, dL⟩ := homogeneous_add (K := K)
  have iX := irreducible_addX (K := K) h2
  have iN := irreducible_addN (K := K) h2
  have iL := irreducible_addL (K := K) h2 h3
  have X0 := mul_ne_zero (pow_ne_zero 2 v0) iX.ne_zero
  have N0 := mul_ne_zero (pow_ne_zero 3 v0) iN.ne_zero
  have L0 := mul_ne_zero (pow_ne_zero 4 v0) iL.ne_zero
  have bot : ∀ {d}, 3 < d → gain I W d = 0 → ∀ {t}, t ∈ W d → t = 0 := fun {d} hd h0 t ht => by
    rwa [G.eq_of_gain h0, hI d hd] at ht
  have one : ∀ {t}, t ∈ W 1 → t = 0 := fun ht => (low_addWeight (hom ht)).1 rfl
  have zero := killOdd_of_gain G hI hom
  have oX : killOdd (addX x h r : B K) ≠ 0 := fun e => by
    have h4 : (4 : K) ≠ 0 := by simpa [show (2 : K) ^ 2 = 4 by norm_num] using pow_ne_zero 2 h2
    simpa [killOdd, addX, map_ofNat, h4] using congrArg (eval ![0, 1, 0, 0]) e
  have oL : killOdd (addL x h n r : B K) ≠ 0 := fun e => by
    have h4 : (4 : K) ≠ 0 := by simpa [show (2 : K) ^ 2 = 4 by norm_num] using pow_ne_zero 2 h2
    have h8 : (8 : K) ≠ 0 := by simpa [show (2 : K) ^ 3 = 8 by norm_num] using pow_ne_zero 3 h2
    simpa [killOdd, addL, map_ofNat, h4, h8] using congrArg (eval ![0, 1, 0, 0]) e
  obtain ⟨d₁, hd₁, ⟨t₁, m₁, z₁, v₁, p₁⟩, -⟩ := Grades.exists_least iX.prime mX X0 (dvd_mul_left _ _)
  obtain ⟨d₂, hd₂, ⟨t₂, m₂, z₂, v₂, p₂⟩, min₂⟩ := Grades.exists_least iN.prime mN N0 (dvd_mul_left _ _)
  obtain ⟨d₃, hd₃, ⟨t₃, m₃, z₃, v₃, p₃⟩, min₃⟩ := Grades.exists_least iL.prime mL L0 (dvd_mul_left _ _)
  have w₁ := weight_le_of_dvd dX (hom m₁) z₁ v₁
  have w₂ := weight_le_of_dvd dN (hom m₂) z₂ v₂
  have w₃ := weight_le_of_dvd dL (hom m₃) z₃ v₃
  have two : ∀ {d t}, 3 < d → t ∈ W d → t ≠ 0 → ¬IsProd W d t → 2 ≤ gain I W d := fun hd m z p => by
    by_contra hc
    exact p (G.isProd_of_gain (hI _ hd) (by omega) m z)
  have more : ∀ θ {d t}, 3 < θ → 2 * θ ≤ d + 1 → t ∈ W d → t ≠ 0 → ¬IsProd W d t →
      below I W θ + 2 ≤ below I W d := fun θ d t hθ hd m z p => by
    by_contra hc
    exact p (G.isProd_of_below (θ := θ) (fun e he => hI e (by omega)) hd (by omega) (by omega) m z)
  have g₁ := two (by omega) m₁ z₁ p₁
  have g₂ := two (by omega) m₂ z₂ p₂
  have g₃ := two (by omega) m₃ z₃ p₃
  have seven : 1 ≤ below I W 7 := G.first hI (by omega) m₁ z₁
  have s₄ := below_add (I := I) (W := W) (show 4 < 5 by omega)
  have s₅ := below_mono (I := I) (W := W) (show 5 ≤ 6 by omega)
  have b₁ : 7 ≤ d₁ → 2 ≤ below I W d₁ := fun h7 => le_of_add_le_right (more 4 (by omega) (by omega) m₁ z₁ p₁)
  have b₁' : 1 ≤ below I W d₁ := by
    by_contra hc
    obtain rfl : d₁ = 6 := by omega
    obtain ⟨c, hc0, rfl⟩ := eq_smul_of_dvd hw0 dX (hom m₁) z₁ v₁
    simpa [hc0, oX] using zero (by omega) 6 (by omega) m₁
  have b₂ : 2 ≤ below I W d₂ := le_of_add_le_right (more 4 (by omega) (by omega) m₂ z₂ p₂)
  have b₃ : 3 ≤ below I W d₃ := by
    by_cases h12 : d₃ = 12
    swap
    · have := more 7 (by omega) (by omega) m₃ z₃ p₃
      omega
    have := more 6 (by omega) (by omega) m₃ z₃ p₃
    by_contra hc
    subst h12
    obtain ⟨c, hc0, rfl⟩ := eq_smul_of_dvd hw0 dL (hom m₃) z₃ v₃
    simpa [hc0, oL] using zero (by omega) 12 (by omega) m₃
  have b₄ : 3 ≤ below I W (2 * w + 6) := by
    rcases hd₁.lt_or_eq with hl | rfl
    · have := below_add (I := I) (W := W) hl
      omega
    by_contra hc
    rcases (by omega : w = 2 ∨ w = 3 ∨ 4 ≤ w) with rfl | rfl | h4
    · have := more 5 (by omega) (by omega) m₁ z₁ p₁
      have e := zero (by omega) _ (by omega) mX
      rw [LinearMap.mem_ker, AlgHom.toLinearMap_apply, map_mul, map_pow,
        ((low_addWeight hv).2.2.1 (.inl rfl)).1] at e
      exact mul_ne_zero (pow_ne_zero 2 v0) oX e
    · have := more 6 (by omega) (by omega) m₁ z₁ p₁
      have s₅ := below_add (I := I) (W := W) (show 5 < 6 by omega)
      have s₆ : below I W 7 = _ := below_succ (I := I) (W := W) 6
      have z₄ : ∀ {t}, t ∈ W 4 → t = 0 := bot (by omega) (by omega)
      have z₅ : ∀ {t}, t ∈ W 5 → t = 0 := bot (by omega) (by omega)
      have none : ∀ d, 3 < d → (∀ i j, i + j = d → i ≠ 0 → j ≠ 0 → (∀ {t}, t ∈ W i → t = 0) ∨
          ∀ {t}, t ∈ W j → t = 0) → ∀ {t}, t ∈ W d → t = 0 := fun d hd H t ht =>
        G.le_of (J := ⊥) (hI d hd).le (fun i j hi hj e f hf g hg _ =>
          (H i j e hi hj).elim (fun z => by simp [z hf]) fun z => by simp [z hg]) ht
      have z₇ : ∀ {t}, t ∈ W 7 → t = 0 := none 7 (by omega) fun i j e hi hj => by
        obtain rfl : j = 7 - i := by omega
        have : i < 7 := by omega
        interval_cases i <;> first | exact absurd rfl hi | exact .inl ‹_› | exact .inr ‹_›
      have z₁₀ : ∀ {t}, t ∈ W 10 → t = 0 := fun {t} ht => by
        by_contra t0
        have := G.gain_pos (hI _ (by omega)) ht t0
        have := below_add₂ (I := I) (W := W) (show 7 ≤ 8 by omega) (show 8 < 10 by omega)
          (show 10 < 2 * 3 + 6 by omega)
        have z₈ : ∀ {t}, t ∈ W 8 → t = 0 := bot (by omega) (by omega)
        refine t0 (none 10 (by omega) (fun i j e hi hj => ?_) ht)
        obtain rfl : j = 10 - i := by omega
        have : i < 10 := by omega
        interval_cases i <;> first | exact absurd rfl hi | exact .inl ‹_› | exact .inr ‹_›
      have fix : ∀ d, d ≤ 12 → d % 3 = 0 → d ≠ 0 →
          W d ≤ LinearMap.eqLocus killEven.toLinearMap LinearMap.id := fun d => by
        induction d using Nat.strong_induction_on with
        | _ d ih =>
          intro hd hd' d0
          by_cases e3 : d = 3
          · exact fun t ht => (low_addWeight (hom ht)).2.2.2 e3
          refine G.le_of (hI d (by omega) ▸ bot_le) fun i j hi hj e f hf g hg _ => ?_
          change killEven _ = _
          by_cases h3 : i % 3 = 0
          · exact (map_mul ..).trans (congrArg₂ _ (ih i (by omega) (by omega) h3 hi hf)
              (ih j (by omega) (by omega) (by omega) hj hg))
          have : ∀ {i t}, i % 3 = 1 → i ≤ 12 → t ∈ W i → t = 0 := fun {i t} h₁ h₂ ht => by
            rcases (by omega : i = 1 ∨ i = 4 ∨ i = 7 ∨ i = 10) with rfl | rfl | rfl | rfl
            exacts [one ht, z₄ ht, z₇ ht, z₁₀ ht]
          by_cases h1 : i % 3 = 1
          · simp [this h1 (by omega) hf]
          · simp [this (by omega) (by omega) hg]
      have e : killEven _ = _ := fix _ (by omega) (by omega) (by omega) mX
      rw [map_mul, map_pow, (low_addWeight hv).2.2.2 rfl, LinearMap.id_apply] at e
      refine oX ?_
      rw [← mul_left_cancel₀ (pow_ne_zero 2 v0) e]
      simp [killOdd, killEven, addX, map_ofNat]
    · have := more 7 (by omega) (by omega) m₁ z₁ p₁
      omega
  have ga := G.gain_pos (hI _ (by omega)) mX X0
  have gb := G.gain_pos (hI _ (by omega)) mN N0
  have gc := G.gain_pos (hI _ (by omega)) mL L0
  have ab := below_add (I := I) (W := W) (show 2 * w + 6 < 3 * w + 9 by omega)
  have bc := below_add (I := I) (W := W) (show 3 * w + 9 < 4 * w + 12 by omega)
  rw [below_succ]
  by_contra hc
  rcases lt_trichotomy d₃ (2 * w + 6) with hl | rfl | hl
  · have := below_add (I := I) (W := W) hl
    omega
  · have a₂ : 2 * w + 6 ≤ d₂ := by
      by_contra hl
      have := below_add (I := I) (W := W) (not_le.1 hl)
      omega
    have split : ∀ {T y : B K} {d}, Prime T → T ∣ y → IsProd W d y →
        ∃ i j, j ≠ 0 ∧ i + j = d ∧ ∃ f ∈ W i, ∃ g ∈ W j, y = f * g ∧ T ∣ f := by
      rintro T _ d hT hd ⟨i, j, hi, hj, e, f, hf, g, hg, rfl⟩
      rcases hT.dvd_or_dvd hd with hd | hd
      exacts [⟨i, j, hj, e, f, hf, g, hg, rfl, hd⟩, ⟨j, i, hi, by omega, g, hg, f, hf, mul_comm .., hd⟩]
    obtain ⟨i, j, j0, e, b, hb, g, hg, eb, vb⟩ := split iN.prime (dvd_mul_left _ _)
      (G.isProd_of_gain (hI _ (by omega)) (by omega) mN N0)
    have b0 : b ≠ 0 := left_ne_zero_of_mul (eb ▸ N0)
    have g0 : g ≠ 0 := right_ne_zero_of_mul (eb ▸ N0)
    obtain rfl : i = 2 * w + 6 := by
      by_contra hi
      have : d₂ ≤ i := not_lt.1 fun hl => b0 (min₂ i hl b hb vb)
      have := G.gain_pos (hI _ (by omega)) hb b0
      have := below_add₂ (I := I) (W := W) le_rfl (show 2 * w + 6 < i by omega) (show i < 3 * w + 9 by omega)
      omega
    have ng : ¬addN x h n r ∣ g := fun hd => g0 (min₂ j (by omega) g hg hd)
    obtain ⟨i', j', j0', e', c, hc', q, hq, ec, vc⟩ := split iL.prime (dvd_mul_left _ _)
      (G.isProd_of_gain (hI _ (by omega)) (by omega) mL L0)
    have c0 : c ≠ 0 := left_ne_zero_of_mul (ec ▸ L0)
    have q0 : q ≠ 0 := right_ne_zero_of_mul (ec ▸ L0)
    have hi' : 2 * w + 6 ≤ i' := not_lt.1 fun hl => c0 (min₃ i' hl c hc' vc)
    have gi := G.gain_pos (hI _ (by omega)) hc' c0
    by_cases eb' : i' = 3 * w + 9
    · subst eb'
      obtain ⟨κ, rfl⟩ := G.exists_smul (hI _ (by omega)) (by omega) mN N0 hc'
      have : addL x h n r ∣ (κ • addN x h n r) * q :=
        ⟨v, mul_left_cancel₀ (pow_ne_zero 3 v0) (by
          simp only [smul_eq_C_mul] at ec ⊢
          linear_combination -ec)⟩
      rcases iL.prime.dvd_or_dvd this with hd | hd
      · have := weight_le_of_dvd dL (smul_eq_C_mul (addN x h n r : B K) κ ▸ dN.C_mul κ)
          (smul_ne_zero (left_ne_zero_of_smul c0) iN.ne_zero) hd
        omega
      · exact q0 (min₃ j' (by omega) q hq hd)
    obtain rfl : i' = 2 * w + 6 := by
      by_contra hi
      rcases lt_or_gt_of_ne eb' with hl | hl
      · have := below_add₂ (I := I) (W := W) le_rfl (show 2 * w + 6 < i' by omega) hl
        omega
      · have := below_add₂ (I := I) (W := W) le_rfl hl (show i' < 4 * w + 12 by omega)
        omega
    obtain rfl : j' = 2 * w + 6 := by omega
    have pair := fun t ht => G.exists_pair (t := t) (hI _ (by omega)) (by omega) mX hb X0 (fun κ eκ => by
      have : addN x h n r ∣ (κ • addX x h r) * g :=
        ⟨v, mul_left_cancel₀ (pow_ne_zero 2 v0) (by
          rw [← eκ] at eb
          simp only [smul_eq_C_mul] at eb ⊢
          linear_combination -eb)⟩
      have := weight_le_of_dvd dN (smul_eq_C_mul (addX x h r : B K) κ ▸ dX.C_mul κ)
        (smul_ne_zero (left_ne_zero_of_smul (eκ ▸ b0)) iX.ne_zero) ((iN.prime.dvd_or_dvd this).resolve_right ng)
      omega) ht
    obtain ⟨s, t, rfl⟩ := pair c hc'
    obtain ⟨s', t', rfl⟩ := pair q hq
    exact pencil h2 h3 v0 eb.symm ng (fun hd => by
      have := weight_le_of_dvd (hom hg) hv v0 hd
      omega) ec.symm
  have rest : below I W (3 * w + 9) ≤ 4 := by
    rcases lt_trichotomy d₃ (3 * w + 9) with hl' | rfl | hl'
    · have := below_add₂ (I := I) (W := W) le_rfl hl hl'
      omega
    · omega
    · rcases hd₃.lt_or_eq with hl'' | rfl
      · have := below_add₂ (I := I) (W := W) le_rfl hl' hl''
        omega
      · omega
  have six : 3 ≤ below I W 7 := by
    rcases hd₁.lt_or_eq with hl | rfl
    · have := below_add (I := I) (W := W) hl
      obtain rfl : d₁ = 6 := by omega
      have : below I W 7 = _ := below_succ (I := I) (W := W) 6
      omega
    · omega
  rcases hd₂.lt_or_eq with hl | rfl
  · have := below_add (I := I) (W := W) hl
    have := below_mono (I := I) (W := W) (show 7 ≤ d₂ by omega)
    omega
  · have := more 7 (by omega) (by omega) m₂ z₂ p₂
    omega

variable {u : B K} (hu : u ≠ 0) {k : ℕ} {V : Submodule K (B K)} (hV : HReach addWeight k V)
include hu hV

theorem homogeneous_addition_bounds_scaled (hX : u ^ 2 * addX x h r ∈ V) (hN : u ^ 3 * addN x h n r ∈ V)
    (hL : u ^ 4 * addL x h n r ∈ V) : 8 ≤ k ∧ ((u ^ 3 * addN x h n r) ^ 2 ∈ V → 9 ≤ k) := by
  obtain ⟨v, w, v0, hv, top⟩ := hV.top hu
  obtain ⟨dX, dN, dL⟩ := homogeneous_add (K := K)
  replace hX := top _ _ _ dX hX
  replace hN := top _ _ _ dN hN
  replace hL := top _ _ _ dL hL
  suffices 8 ≤ k ∧ (v ^ 6 * addN x h n r ^ 2 ∈ V → 9 ≤ k) from ⟨this.1, fun hg =>
    this.2 (top _ _ _ (dN.pow 2) (by rwa [mul_pow, ← pow_mul] at hg))⟩
  have hw0 : ∀ i, addWeight i ≠ 0 := by decide
  rcases Nat.eq_zero_or_pos w with rfl | hw
  · obtain ⟨c, rfl⟩ := eq_C_of_weight_zero hw0 hv
    have := homogeneous_addition_bounds h2 h3 hV (smul_of_C_pow v0 hX) (smul_of_C_pow v0 hN) (smul_of_C_pow v0 hL)
    exact ⟨this.1, fun hg => this.2 (smul_of_C_pow v0 hg)⟩
  have G := hV.grades hw0
  have hI : ∀ e, 3 < e → part addWeight (inputs K (Fin 4)) e = ⊥ := fun e he =>
    part_inputs_eq_bot (by omega) fun i => by fin_cases i <;> simp [addWeight] <;> omega
  have hw' : w ≠ 1 := fun e => v0 ((low_addWeight hv).1 e)
  have := eight_le_below h2 h3 G hI (fun hm => hm.2) v0 hv (by omega) ⟨hX, (hv.pow 2).mul dX⟩
    ⟨hN, (hv.pow 3).mul dN⟩ ⟨hL, (hv.pow 4).mul dL⟩
  refine ⟨this.trans (G.below_le _), fun hg => ?_⟩
  have h₁ := G.gain_pos (d := 6 * w + 18) (hI _ (by omega)) ⟨hg, (hv.pow 6).mul (dN.pow 2)⟩
    (mul_ne_zero (pow_ne_zero 6 v0) (pow_ne_zero 2 (irreducible_addN h2).ne_zero))
  have h₂ := below_add₂ (I := part addWeight (inputs K (Fin 4))) (W := part addWeight V)
    (show 4 * w + 12 + 1 ≤ 6 * w + 18 by omega) (Nat.lt_succ_self _) (Nat.lt_succ_self _)
  have := G.below_le (6 * w + 18).succ.succ
  omega

/-- STATUS: Over any field of characteristic not 2 or 3, a division-free program in which every factor is homogeneous
for the weights 2, 2, 3, 3 of the free inputs `X, h, N, r` needs at least eight multiplications for `u² X', u³ N', u⁴ L'` of the sum
of two points `(X, N)`, `(X + h, N + r)` over one denominator, for any polynomial `u ≠ 0`, the new denominator not counted
(eight are enough for `u = 1`, `isLeast_eight_homogeneous_addition`). -/
theorem eight_le_homogeneous_addition (hX : u ^ 2 * addX x h r ∈ V) (hN : u ^ 3 * addN x h n r ∈ V)
    (hL : u ^ 4 * addL x h n r ∈ V) : 8 ≤ k :=
  (homogeneous_addition_bounds_scaled h2 h3 hu hV hX hN hL).1

/-- STATUS: Over any field of characteristic not 2 or 3, a division-free program in which every factor is homogeneous
for the weights 2, 2, 3, 3 of the free inputs `X, h, N, r` needs at least nine multiplications for `u² X', u³ N', u⁴ L'` of that sum
and the square of `u³ N'`, for any polynomial `u ≠ 0` (nine are enough for `u = 1`, `isLeast_nine_homogeneous_addition`). -/
theorem nine_le_homogeneous_addition (hX : u ^ 2 * addX x h r ∈ V) (hN : u ^ 3 * addN x h n r ∈ V)
    (hL : u ^ 4 * addL x h n r ∈ V) (hg : (u ^ 3 * addN x h n r) ^ 2 ∈ V) : 9 ≤ k :=
  (homogeneous_addition_bounds_scaled h2 h3 hu hV hX hN hL).2 hg

end NistP.LowerBound
