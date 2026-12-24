import NistP.Formulas.LowerBound.HomogeneousAdditionScaled
import NistP.Formulas.Addition.LadderCoz8m3s

/-!
# The polynomials of a ladder step

Factorisations for `NistP.Formulas.LowerBound.HomogeneousLadder`. The variables are `q, r, u, v` of weights `2, 2, 3, 3`, and
`d = (q - r)²`. The results of `ladder-coz-8m3s` are `q' = d ρ`, `r' = u³ v`, `u' = d μ`, `v' = u³ γ`, with `u' - v' = φ (q' - r')`.
`addWeight` is `2, 2, 3, 3`, `killOdd` sets `u = v = 0` and `killEven` sets `q = r = 0` (the files that define them call the
variables `X, h, N, r`).
-/
namespace NistP.LowerBound.Ladder

open MvPolynomial

variable {K : Type*} [Field K]

local notation "q" => (X 0 : B K)
local notation "r" => (X 1 : B K)
local notation "u" => (X 2 : B K)
local notation "v" => (X 3 : B K)
local notation "d" => ((q - r) ^ 2 : B K)

noncomputable def ρ : B K := r * u ^ 2 - q * (u * v) + q ^ 2 * d
noncomputable def γ : B K := u * v * (u + v) - d * (q * v + r * u)
noncomputable def μ : B K := -2 * q ^ 3 * d ^ 2 + q * d * u * ((q - 2 * r) * u + 3 * q * v) + u ^ 2 * v * (r * u - q * v)
noncomputable def φ : B K := u ^ 2 + u * v - 2 * q * d

theorem eval_prog : Formulas.ladder_coz_8m3s.prog.eval [q, r, u, v] = [d * ρ, u ^ 3 * v, d * μ, (u ^ 3 * γ : B K)] := by
  simp [Formulas.ladder_coz_8m3s.prog, Slp.eval, Slp.runLines, Expr.eval, ρ, γ, μ]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

theorem difference : d * μ = φ * (d * ρ - u ^ 3 * v) + (u ^ 3 * γ : B K) := by
  simp only [ρ, γ, μ, φ]; ring

theorem homogeneous : IsWeightedHomogeneous addWeight (d : B K) 4 ∧ IsWeightedHomogeneous addWeight (ρ : B K) 8 ∧
    IsWeightedHomogeneous addWeight (γ : B K) 9 ∧ IsWeightedHomogeneous addWeight (μ : B K) 14 := by
  have hq := isWeightedHomogeneous_X K addWeight 0
  have hr := isWeightedHomogeneous_X K addWeight 1
  have hu := isWeightedHomogeneous_X K addWeight 2
  have hv := isWeightedHomogeneous_X K addWeight 3
  have hd : IsWeightedHomogeneous addWeight (d : B K) 4 := (hq.sub hr).pow 2
  refine ⟨hd, ((hr.mul (hu.pow 2)).sub (hq.mul (hu.mul hv))).add ((hq.pow 2).mul hd),
    ((hu.mul hv).mul (hu.add hv)).sub (hd.mul ((hq.mul hv).add (hr.mul hu))), ?_⟩
  convert (((((hq.pow 3).C_mul (-2)).mul (hd.pow 2)).add (((hq.mul hd).mul hu).mul
    (((hq.sub (hr.C_mul 2)).mul hu).add ((hq.C_mul 3).mul hv)))).add (((hu.pow 2).mul hv).mul
      ((hr.mul hu).sub (hq.mul hv))) : IsWeightedHomogeneous addWeight _ 14) using 1
  · simp only [μ, map_neg, map_ofNat]
  · rfl

/-- The substitution of constants for `u` and `v`. -/
noncomputable def at₂ (a b : K) : B K →ₐ[K] B K := aeval ![q, r, C a, C b]

theorem at₂_killOdd (a b : K) (f : B K) : at₂ a b (killOdd f) = killOdd f := by
  have : (at₂ a b).comp killOdd = killOdd := by
    ext1 i; fin_cases i <;> simp [at₂, killOdd]
  exact DFunLike.congr_fun this f

/-- A polynomial of a weight that 3 does not divide vanishes at `q = r = 0`; one of weight six is a cubic form in `q, r`
plus a quadratic form in `u, v`. -/
theorem parts {f : B K} {e : ℕ} (hf : IsWeightedHomogeneous addWeight f e) :
    (e % 3 ≠ 0 → killEven f = 0) ∧ (e = 6 → killEven (killOdd f) = 0 ∧ killOdd (killEven f) = 0 ∧
      f = killOdd f + killEven f ∧ ∃ a b c : K, killEven f = C a * u ^ 2 + C b * (u * v) + C c * v ^ 2) := by
  induction hf using IsWeightedHomogeneous.induction_on with
  | zero => exact ⟨by simp, fun _ => ⟨by simp, by simp, by simp, 0, 0, 0, by simp⟩⟩
  | add f g _ _ hf hg =>
    refine ⟨fun e => by rw [map_add, hf.1 e, hg.1 e, add_zero], fun e => ?_⟩
    obtain ⟨f₁, f₂, f₃, a, b, c, f₄⟩ := hf.2 e
    obtain ⟨g₁, g₂, g₃, a', b', c', g₄⟩ := hg.2 e
    exact ⟨by simp [f₁, g₁], by simp [f₂, g₂], by rw [map_add, map_add]; linear_combination f₃ + g₃,
      a + a', b + b', c + c', by simp only [map_add, f₄, g₄]; ring⟩
  | monomial s c hs =>
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_four] at hs
    simp only [addWeight, smul_eq_mul, Matrix.cons_val] at hs
    rw [monomial_eq, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_four]
    refine ⟨fun _ => ?_, fun _ => ?_⟩
    · have : s 0 ≠ 0 ∨ s 1 ≠ 0 := by omega
      rcases this with this | this <;> simp [killEven, this]
    by_cases h0 : s 2 = 0 ∧ s 3 = 0
    · have : s 0 ≠ 0 ∨ s 1 ≠ 0 := by omega
      rcases this with this | this <;>
        exact ⟨by simp [killEven, killOdd, this], by simp [killEven, this], by simp [killEven, killOdd, this, h0],
          0, 0, 0, by simp [killEven, this]⟩
    have : s 0 = 0 ∧ s 1 = 0 ∧ (s 2 = 2 ∧ s 3 = 0 ∨ s 2 = 1 ∧ s 3 = 1 ∨ s 2 = 0 ∧ s 3 = 2) := by omega
    obtain ⟨h₀, h₁, ⟨h₂, h₃⟩ | ⟨h₂, h₃⟩ | ⟨h₂, h₃⟩⟩ := this <;> rw [h₀, h₁, h₂, h₃] <;>
      refine ⟨by simp [killOdd], by simp [killEven, killOdd], by simp [killEven, killOdd], ?_⟩
    exacts [⟨c, 0, 0, by simp [killEven]⟩, ⟨0, c, 0, by simp [killEven]⟩, ⟨0, 0, c, by simp [killEven]⟩]

theorem relPrime {p f : B K} (hp : Irreducible p) (x : Fin 4 → K) (h : eval x p = 0) (hf : eval x f ≠ 0) :
    IsRelPrime p f :=
  hp.isRelPrime_iff_not_dvd.2 (by rintro ⟨c, rfl⟩; simp [h] at hf)

theorem irreducible_linear {t f g : B K} (i : Fin 4) (hf0 : f ≠ 0) (hf : f ∈ supported K {i}ᶜ)
    (hg : g ∈ supported K {i}ᶜ) (h : IsRelPrime f g) (e : t = f * X i + g) : Irreducible t :=
  e ▸ irreducible_mul_X_add _ _ i hf0 (fun hi => mem_supported.1 hf hi rfl) (fun hi => mem_supported.1 hg hi rfl) h

local macro "supp" : tactic => `(tactic| repeat' first
  | with_reducible exact X_mem_supported.2 (by simp) | with_reducible exact ofNat_mem _ _
  | exact Subalgebra.algebraMap_mem _ _ | with_reducible exact one_mem _
  | with_reducible apply pow_mem | with_reducible apply sub_mem | with_reducible apply add_mem
  | with_reducible apply neg_mem | with_reducible apply mul_mem)

theorem irr (i : Fin 4) : Irreducible (X i : B K) := X_prime.irreducible

theorem irreducible_ρ : Irreducible (ρ : B K) :=
  irreducible_linear 3 (f := -(q * u)) (g := r * u ^ 2 + q ^ 2 * d) (by simp) (by supp) (by supp)
    ((relPrime (irr 0) ![0, 1, 1, 0] (by simp) (by simp)).mul_left
      (relPrime (irr 2) ![1, 0, 0, 0] (by simp) (by simp))).neg_left (by rw [ρ]; ring)

theorem irreducible_pencil {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) :
    Irreducible (a • (d * ρ) + b • (u ^ 3 * v) : B K) := by
  have iδ : Irreducible (q - r : B K) :=
    irreducible_linear 0 (f := 1) (g := -r) one_ne_zero (by supp) (by supp) isRelPrime_one_left (by ring)
  have iℓ : Irreducible (C a * r + C b * q : B K) := irreducible_linear 1 (f := C a) (g := C b * q)
    (by simpa) (by supp) (by supp) (ha.isUnit.map C).isRelPrime_left rfl
  have h₁ : IsRelPrime (C b * u ^ 2 - C a * q * d : B K) (r * u ^ 2 + q ^ 2 * d) := fun p h₁ h₂ =>
    (((relPrime (irr 2) ![1, 0, 0, 0] (by simp) (by simpa)).pow_left (m := 2)).mul_left
      (relPrime iℓ ![0, 0, 1, 0] (by simp) (by simpa))) (by
        convert (h₂.mul_left (C a)).add (h₁.mul_left q) using 1
        ring) h₁
  refine irreducible_linear 3 (f := u * (C b * u ^ 2 - C a * q * d)) (g := C a * (d * (r * u ^ 2 + q ^ 2 * d)))
    (fun e => hb (by simpa using congrArg (eval ![0, 0, 1, 0]) e)) (by supp) (by supp)
    ((relPrime (irr 2) ![1, 0, 0, 0] (by simp) (by simpa)).mul_left ((ha.isUnit.map C).isRelPrime_right.mul_right
      ((relPrime iδ ![0, 0, 1, 0] (by simp) (by simpa)).symm.pow_right.mul_right h₁))) ?_
  simp only [ρ, smul_eq_C_mul]; ring

theorem irreducible_γ (h2 : (2 : K) ≠ 0) : Irreducible (γ : B K) := by
  let σ : B K ≃ₐ[K] B K := AlgEquiv.ofAlgHom (aeval ![q + r, r, u, v]) (aeval ![q - r, r, u, v])
    (by ext1 i; fin_cases i <;> simp) (by ext1 i; fin_cases i <;> simp)
  have iℓ : Irreducible (u + v : B K) :=
    irreducible_linear 2 (f := 1) (g := v) one_ne_zero (by supp) (by supp) isRelPrime_one_left (by ring)
  refine (MulEquiv.irreducible_iff σ).1 (irreducible_linear 1 (f := -(q ^ 2 * (u + v)))
    (g := v * (u * (u + v) - q ^ 3)) (by simp [iℓ.ne_zero]) (by supp) (by supp)
    ((relPrime (irr 0) ![0, 0, 1, 1] (by simp) (by simpa [one_add_one_eq_two])).pow_left.mul_left
      (relPrime iℓ ![1, 0, -1, 1] (by simp) (by simp))).neg_left ?_)
  simp [σ, γ]
  ring

private theorem elim {R : Type*} [CommRing R] [IsDomain R] {a b m₀ m₂ m₄ m₆ : R} (hb : b ≠ 0)
    (h : Polynomial.C a + Polynomial.C b * Polynomial.X ^ 2 ∣ Polynomial.C m₀ + Polynomial.C m₂ * Polynomial.X ^ 2
      + Polynomial.C m₄ * Polynomial.X ^ 4 + Polynomial.C m₆ * Polynomial.X ^ 6) :
    m₀ * b ^ 3 - m₂ * a * b ^ 2 + m₄ * a ^ 2 * b - m₆ * a ^ 3 = 0 := by
  have : Polynomial.C a + Polynomial.C b * Polynomial.X ^ 2
      ∣ Polynomial.C (m₀ * b ^ 3 - m₂ * a * b ^ 2 + m₄ * a ^ 2 * b - m₆ * a ^ 3) := by
    convert (h.mul_left (Polynomial.C b ^ 3)).sub (dvd_mul_right _ (Polynomial.C (m₂ * b ^ 2 - m₄ * a * b + m₆ * a ^ 2)
      + Polynomial.C (m₄ * b ^ 2 - m₆ * a * b) * Polynomial.X ^ 2
      + Polynomial.C (m₆ * b ^ 2) * Polynomial.X ^ 4)) using 1
    simp only [map_add, map_sub, map_mul, map_pow]; ring
  refine Polynomial.C_eq_zero.1 (Polynomial.eq_zero_of_dvd_of_natDegree_lt this ?_)
  rw [Polynomial.natDegree_C, add_comm, Polynomial.natDegree_add_C, Polynomial.natDegree_C_mul_X_pow _ _ hb]
  omega

theorem d_ne : (d : B K) ≠ 0 := fun e => by simpa using congrArg (eval ![1, 0, 0, 0]) e

/-- No polynomial of weight six divides both `d q` and `d (c q + r)`. -/
theorem not_dvd_both {w : B K} (hw : IsWeightedHomogeneous addWeight w 6) (c : K) (h₁ : w ∣ d * q)
    (h₂ : w ∣ d * (C c * q + r)) : False := by
  have hq := isWeightedHomogeneous_X K addWeight 0
  obtain ⟨a, ha, e₁⟩ := eq_smul_of_dvd (by decide) hw (homogeneous.1.mul hq) (mul_ne_zero d_ne (X_ne_zero _)) h₁
  obtain ⟨b, -, e₂⟩ := eq_smul_of_dvd (by decide) hw
    (homogeneous.1.mul ((hq.C_mul c).add (isWeightedHomogeneous_X K addWeight 1)))
    (mul_ne_zero d_ne fun e => by simpa using congrArg (eval ![0, 1, 0, 0]) e) h₂
  have : C a * (C c * q + r) = C b * q := mul_left_cancel₀ d_ne (by
    simp only [smul_eq_C_mul] at e₁ e₂
    linear_combination C a * e₂ - C b * e₁)
  exact ha (by simpa using congrArg (eval ![0, 1, 0, 0]) this)

variable (h2 : (2 : K) ≠ 0)
include h2

/-- If `w` of weight six does not vanish at `u = v = 0` and divides `u' + (c - 1) v'`, then `c = 0` and `w` is a multiple of
`φ` (for `2 ≠ 0`). -/
theorem factor_six {w : B K} (hw : IsWeightedHomogeneous addWeight w 6) (w0 : killOdd w ≠ 0) {c : K}
    (h : w ∣ φ * (d * ρ - u ^ 3 * v) + c • (u ^ 3 * γ)) : c = 0 ∧ ∃ a : K, a ≠ 0 ∧ w = a • φ := by
  obtain ⟨-, -, e, b₁, b₂, b₃, e₂⟩ := (parts hw).2 rfl
  let θ : B K →ₐ[K] Polynomial (B K) := aeval ![Polynomial.C q, Polynomial.C r, Polynomial.C u * Polynomial.X,
    Polynomial.C v * Polynomial.X]
  have θC : ∀ a : K, θ (C a) = Polynomial.C (C a) := fun a => by simp [θ, Polynomial.algebraMap_apply]
  have θ₀ : θ (killOdd w) = Polynomial.C (killOdd w) := by
    have : θ.comp killOdd = Polynomial.CAlgHom.comp killOdd := by
      ext1 i; fin_cases i <;> simp [θ, killOdd]
    exact DFunLike.congr_fun this w
  have fix := fun a b : K => at₂_killOdd a b w
  rw [e₂] at e
  clear e₂
  generalize killOdd w = W at *
  have h' := map_dvd θ h
  have two : (2 : B K) ≠ 0 := fun e => h2 (by simpa [map_ofNat] using congrArg constantCoeff e)
  rw [show θ w = Polynomial.C W + Polynomial.C (C b₁ * u ^ 2 + C b₂ * (u * v) + C b₃ * v ^ 2) * Polynomial.X ^ 2 by
      rw [e]; simp only [map_add, map_mul, map_pow, θ₀, θC]; simp [θ]; ring,
    show θ (φ * (d * ρ - u ^ 3 * v) + c • (u ^ 3 * γ)) = Polynomial.C (-2 * q ^ 3 * d ^ 3)
      + Polynomial.C (q * d ^ 2 * u * ((q - 2 * r) * u + 3 * q * v)) * Polynomial.X ^ 2
      + Polynomial.C (d * u ^ 2 * ((1 - C c) * r * u ^ 2 + ((1 - C c) * q + r) * u * v - q * v ^ 2)) * Polynomial.X ^ 4
      + Polynomial.C ((C c - 1) * u ^ 4 * v * (u + v)) * Polynomial.X ^ 6 by
      simp only [φ, ρ, γ, smul_eq_C_mul, map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_ofNat, θC]
      simp [θ]; ring] at h'
  by_cases hb : (C b₁ * u ^ 2 + C b₂ * (u * v) + C b₃ * v ^ 2 : B K) = 0
  · rw [hb, add_zero] at e
    rw [hb, map_zero, zero_mul, add_zero, Polynomial.C_dvd_iff_dvd_coeff] at h'
    have h₄ := h' 4
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C] at h₄
    have pt := fun a b : K => map_dvd (at₂ a b) h₄
    simp only [fix] at pt
    have u2 : IsUnit (2 : B K) := by simpa [map_ofNat] using h2.isUnit.map (C : K →+* B K)
    refine (not_dvd_both (e ▸ hw) (1 - c) (u2.dvd_mul_left.1 ?_) (u2.dvd_mul_left.1 ?_)).elim
    · convert (((pt 1 0).mul_left 2).sub (pt 1 1)).sub (pt 1 (-1)) using 1
      simp [at₂]; ring
    · convert (pt 1 1).sub (pt 1 (-1)) using 1
      simp [at₂]; ring
  have E := elim hb h'
  have qd : (q * d : B K) ≠ 0 := mul_ne_zero (X_ne_zero _) d_ne
  obtain rfl : b₃ = 0 := by
    have := congrArg (at₂ 0 1) E
    simp only [map_add, map_sub, map_mul, map_pow, fix] at this
    simpa [at₂, two, sub_eq_zero] using this
  have E' : -2 * q ^ 3 * d ^ 3 * (C b₁ * u + C b₂ * v) ^ 3
      - q * d ^ 2 * ((q - 2 * r) * u + 3 * q * v) * W * (C b₁ * u + C b₂ * v) ^ 2
      + d * ((1 - C c) * r * u ^ 2 + ((1 - C c) * q + r) * u * v - q * v ^ 2) * W ^ 2 * (C b₁ * u + C b₂ * v)
      - (C c - 1) * u * v * (u + v) * W ^ 3 = 0 :=
    mul_left_cancel₀ (pow_ne_zero 3 (X_ne_zero (R := K) 2)) (by rw [map_zero] at E; linear_combination E)
  have m0 : (C b₁ * u + C b₂ * v : B K) ≠ 0 := fun e => hb (by rw [map_zero]; linear_combination u * e)
  clear E h' hb
  by_cases hb₂ : b₂ = 0
  · subst hb₂
    have hb₁ : (C b₁ : B K) ≠ 0 := fun e => m0 (by simp [e])
    have E₁ : -2 * q ^ 3 * d ^ 3 * C b₁ ^ 3 * u ^ 2 - q * d ^ 2 * ((q - 2 * r) * u + 3 * q * v) * W * C b₁ ^ 2 * u
        + d * ((1 - C c) * r * u ^ 2 + ((1 - C c) * q + r) * u * v - q * v ^ 2) * W ^ 2 * C b₁
        - (C c - 1) * v * (u + v) * W ^ 3 = 0 :=
      mul_left_cancel₀ (X_ne_zero (R := K) 2) (by rw [map_zero] at E'; linear_combination E')
    have pt := fun a b : K => congrArg (at₂ a b) E₁
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat, fix] at pt
    simp only [at₂, aeval_X, aeval_C, algebraMap_eq, Matrix.cons_val] at pt
    have p₁ := pt 0 1
    have p₂ := pt 1 1
    have p₃ := pt 1 (-1)
    simp only [map_zero, map_one, map_neg] at p₁ p₂ p₃
    have f₁ : (1 - C c) * W = C b₁ * (q * d) := mul_left_cancel₀ (pow_ne_zero 2 w0) (by linear_combination p₁)
    have f₂ : -2 * (q * d) ^ 2 * C b₁ + d * r * W + q * d * W = 0 :=
      mul_left_cancel₀ (mul_ne_zero two (mul_ne_zero w0 hb₁)) (by
        linear_combination p₂ - p₃ - 2 * (W ^ 2 + q * d * W * C b₁) * f₁)
    have f₃ : -2 * (1 - C c) * q + r + q = 0 := mul_left_cancel₀ (mul_ne_zero hb₁ (mul_ne_zero qd d_ne)) (by
      linear_combination (1 - C c) * f₂ - (d * r + q * d) * f₁)
    simpa using congrArg (eval ![0, 1, 0, 0]) f₃
  have hb₂' : (C b₂ : B K) ≠ 0 := C_ne_zero.2 hb₂
  obtain ⟨κ, hκ, rfl⟩ : ∃ κ : K, κ ≠ 0 ∧ W = -(C κ * C b₂ * (q * d)) := by
    have p := congrArg (at₂ 0 1) E'
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat, fix] at p
    simp only [at₂, aeval_X, aeval_C, algebraMap_eq, Matrix.cons_val, map_zero, map_one] at p
    have : (W + C b₂ * (q * d)) * (W + 2 * C b₂ * (q * d)) = 0 :=
      mul_left_cancel₀ (mul_ne_zero hb₂' qd) (by linear_combination -p)
    rcases mul_eq_zero.1 this with h | h
    · exact ⟨1, one_ne_zero, by rw [map_one]; linear_combination h⟩
    · exact ⟨2, h2, by rw [map_ofNat]; linear_combination h⟩
  have G : -2 * q * (C b₁ * u + C b₂ * v) ^ 3 + C κ * C b₂ * ((q - 2 * r) * u + 3 * q * v) * (C b₁ * u + C b₂ * v) ^ 2
      + (C κ * C b₂) ^ 2 * ((1 - C c) * r * u ^ 2 + ((1 - C c) * q + r) * u * v - q * v ^ 2) * (C b₁ * u + C b₂ * v)
      + (C κ * C b₂) ^ 3 * (C c - 1) * q * u * v * (u + v) = 0 :=
    mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 qd) d_ne) (by linear_combination E')
  have G₁ : 2 * (C b₁ * u + C b₂ * v) = C κ * C b₂ * ((1 - C c) * u + v) := by
    have := congrArg (aeval ![(0 : B K), 1, u, v]) G
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat, aeval_X, aeval_C,
      algebraMap_eq, Matrix.cons_val] at this
    exact mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (C_ne_zero.2 hκ) hb₂') (mul_ne_zero (X_ne_zero (R := K) 2) m0))
      (by linear_combination -this)
  have g₁ := congrArg (eval ![0, 0, 0, 1]) G₁
  have g₂ := congrArg (eval ![0, 0, 1, 0]) G₁
  have g₃ := congrArg (eval ![1, 0, 1, 0]) G
  have g₄ := congrArg (eval ![1, 0, 1, 1]) G
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat, eval_X, eval_C,
    Matrix.cons_val] at g₁ g₂ g₃ g₄
  obtain rfl : κ = 2 := mul_right_cancel₀ hb₂ (by linear_combination -g₁)
  obtain rfl : b₁ = b₂ * (1 - c) := mul_left_cancel₀ h2 (by linear_combination g₂)
  have : (1 - c) ^ 2 * c = 0 := mul_left_cancel₀ (mul_ne_zero h2 (pow_ne_zero 3 hb₂)) (by linear_combination g₃)
  rcases mul_eq_zero.1 this with h | rfl
  · obtain rfl : 1 = c := sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h)
    exact absurd (by linear_combination g₄) (mul_ne_zero h2 (pow_ne_zero 3 hb₂))
  · exact ⟨rfl, b₂, hb₂, by simp only [e, φ, smul_eq_C_mul, map_mul, map_sub, map_one, map_zero, map_ofNat]; ring⟩

theorem killOdd_values : killOdd (d * ρ : B K) ≠ 0 ∧ killOdd (d * μ : B K) ≠ 0 := by
  constructor <;> intro e
  · simpa [killOdd, ρ] using congrArg (eval ![1, 0, 0, 0]) e
  · simpa [killOdd, μ, map_ofNat, h2] using congrArg (eval ![1, 0, 0, 0]) e

theorem irreducible_μ : Irreducible (μ : B K) := by
  have hμ := (homogeneous (K := K)).2.2.2
  have k0 : killOdd (μ : B K) ≠ 0 := right_ne_zero_of_mul (map_mul killOdd (d : B K) μ ▸ (killOdd_values h2).2)
  have μ0 : (μ : B K) ≠ 0 := fun e => k0 (by rw [e, map_zero])
  have small : ∀ f g : B K, ∀ i, μ = f * g → IsWeightedHomogeneous addWeight f i → i ≤ 7 → IsUnit f := by
    intro f g i e hf hi
    have f0 : killOdd f ≠ 0 := left_ne_zero_of_mul (map_mul killOdd f g ▸ e ▸ k0)
    have even : i % 2 ≠ 1 := fun h => f0 ((low_addWeight hf).2.1 h)
    rcases (by omega : i = 0 ∨ (i = 2 ∨ i = 4) ∨ i = 6) with rfl | h | rfl
    · obtain ⟨c, rfl⟩ := eq_C_of_weight_zero (by decide) hf
      exact (IsUnit.mk0 c (by rintro rfl; simp at f0)).map C
    · have pt := fun a b : K => map_dvd (at₂ a b) (Dvd.intro _ e.symm)
      rw [← ((low_addWeight hf).2.2.1 h).1] at pt ⊢
      simp only [at₂_killOdd] at pt
      have u2 : IsUnit (2 : B K) := by simpa [map_ofNat] using h2.isUnit.map (C : K →+* B K)
      have hq : killOdd f ∣ q := u2.dvd_mul_left.1 (by
        convert (((pt 1 0).mul_left 2).sub (pt 1 1)).sub (pt 1 (-1)) using 1
        simp [at₂, μ, map_ofNat]; ring)
      refine relPrime (irr 0) (f := r) ![0, 1, 0, 0] (by simp) (by simp) hq (u2.dvd_mul_left.1 ?_)
      convert ((pt 1 1).sub (pt 1 (-1))).sub (hq.mul_left (6 * q * d)) using 1
      simp [at₂, μ, map_ofNat]; ring
    · exact absurd (factor_six h2 hf f0 (c := 1) (by
        rw [one_smul, ← difference, e]; exact (dvd_mul_right f g).mul_left _)).1 one_ne_zero
  refine ⟨not_isUnit_of_homogeneous hμ (by omega), fun f g e => ?_⟩
  obtain ⟨i, hf⟩ := homogeneous_of_mul (e ▸ hμ) (e ▸ μ0)
  obtain ⟨-, hg⟩ := homogeneous_cofactor hf (e ▸ hμ) (e ▸ μ0)
  by_cases hi : i ≤ 7
  · exact .inl (small f g i e hf hi)
  · exact .inr (small g f _ (e.trans (mul_comm ..)) hg (by omega))

omit h2 in
/-- `a q' + b r' + c (u v - q d)²` with `a ≠ 0` is no product of two polynomials of weight six whose parts in `u, v` lie in
the span of `u²` and `u v`. -/
theorem net {f g : B K} (hf : IsWeightedHomogeneous addWeight f 6) (hg : IsWeightedHomogeneous addWeight g 6)
    {f₁ f₂ g₁ g₂ a b c : K} (ef : killEven f = f₁ • u ^ 2 + f₂ • (u * v)) (eg : killEven g = g₁ • u ^ 2 + g₂ • (u * v))
    (e : f * g = a • (d * ρ) + b • (u ^ 3 * v) + c • (u * v - q * d) ^ 2) : a = 0 := by
  by_contra ha
  obtain ⟨zf, -, ef', -⟩ := (parts hf).2 rfl
  obtain ⟨zg, -, eg', -⟩ := (parts hg).2 rfl
  rw [ef', eg', ef, eg] at e
  have pt := fun a b : K => congrArg (at₂ a b) e
  have e₀ := congrArg killEven e
  simp only [map_add, map_mul, at₂_killOdd, zf, zg, smul_eq_C_mul] at pt e₀
  generalize killOdd f = F at *
  generalize killOdd g = G at *
  have c₁ := congrArg (eval ![0, 0, 1, 0]) e₀
  have c₂ := congrArg (eval ![0, 0, 1, 1]) e₀
  have p₀ := pt 0 0
  have p₁ := pt 1 0
  have p₂ := pt 1 1
  simp [at₂, killEven, ρ, -mul_eq_zero] at c₁ c₂ p₀ p₁ p₂
  have c₁' := congrArg (C : K → B K) c₁
  have c₂' := congrArg (C : K → B K) c₂
  simp only [map_add, map_mul, map_zero] at c₁' c₂'
  have q₁ : F * C g₁ + G * C f₁ = C a * d * r := by linear_combination p₁ - p₀ - c₁'
  have q₂ : F * C g₂ + G * C f₂ = -(C a + 2 * C c) * (q * d) := by linear_combination p₂ - p₁ - c₂' + c₁'
  have q₀ : F * G = (C a + C c) * (q * d) ^ 2 := by linear_combination p₀
  clear p₀ p₁ p₂ c₁' c₂' c₂ e₀ pt e ef eg ef' eg' zf zg hf hg
  wlog h₁ : f₁ = 0 generalizing F G f₁ f₂ g₁ g₂
  · exact this (F := G) (G := F) (f₁ := g₁) (f₂ := g₂) (g₁ := f₁) (g₂ := f₂) (by rw [mul_comm, c₁])
      (by rw [add_comm, q₁]) (by rw [add_comm, q₂]) (by rw [mul_comm, q₀]) ((mul_eq_zero.1 c₁).resolve_left h₁)
  subst h₁
  rw [map_zero, mul_zero, add_zero] at q₁
  have ar : (C a * d * r : B K) ≠ 0 := mul_ne_zero (mul_ne_zero (C_ne_zero.2 ha) d_ne) (X_ne_zero _)
  have hg₁ : g₁ ≠ 0 := by rintro rfl; exact ar (by rw [← q₁, map_zero, mul_zero])
  have r₀ : C a * r * G = C g₁ * (C a + C c) * (q ^ 2 * d) :=
    mul_left_cancel₀ d_ne (by linear_combination C g₁ * q₀ - G * q₁)
  obtain rfl : c = -a := by
    have := congrArg (eval ![1, 0, 0, 0]) r₀
    simp [hg₁] at this
    linear_combination this
  obtain rfl : G = 0 := by simpa [ha] using r₀
  have r₁ : C g₂ * r = C g₁ * q := mul_left_cancel₀ (mul_ne_zero (C_ne_zero.2 ha) d_ne) (by
    rw [map_neg] at q₂
    linear_combination C g₁ * q₂ - C g₂ * q₁)
  exact hg₁ (by simpa using (congrArg (eval ![1, 0, 0, 0]) r₁).symm)

end NistP.LowerBound.Ladder
