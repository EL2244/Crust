import NistP.Formulas.LowerBound.CurveDescent
import Mathlib.Algebra.Polynomial.SpecificDegree

/-!
# One curve without points of order two: divisors of the targets

The result is in `NistP.Formulas.LowerBound.CurveSevenScales`.
-/
set_option maxHeartbeats 200000
namespace NistP.LowerBound.OnCurve

open Polynomial

variable {K : Type*} [Field K] {a b : K}

local notation "ι" => algebraMap K (Fn a b)
local notation "x" => fnX a b
local notation "n" => fnN a b
local notation "l" => fnL a b
local notation "f" => fnF a b
local notation "φ" => ofX a b (dX a b)
local notation "ν" => ofX a b (dN a b)
local notation "lam" => ofX a b (dL a b)
local notation "Pl" => Polynomial (Fn a b)

/-- A monomial in `x, n, l, σ` that fits the weight `d` if `σ` comes with the weight `δ`. -/
def Mon (σ : Fn a b) (δ d : ℕ) (t : Fn a b) : Prop :=
  ∃ (c : K) (i j e r : ℕ), r * δ ≤ d ∧ t = ι c * x ^ i * n ^ j * l ^ e * σ ^ r

theorem Mon.mul {σ t t' : Fn a b} {δ d d' : ℕ} (h : Mon σ δ d t) (h' : Mon σ δ d' t') : Mon σ δ (d + d') (t * t') := by
  obtain ⟨c, i, j, e, r, hr, rfl⟩ := h
  obtain ⟨c', i', j', e', r', hr', rfl⟩ := h'
  exact ⟨c * c', i + i', j + j', e + e', r + r', by rw [add_mul]; omega, by rw [map_mul]; ring⟩

theorem Mon.smul {σ t : Fn a b} {δ d : ℕ} (h : Mon σ δ d t) (c : K) : Mon σ δ d (ι c * t) := by
  simpa using Mon.mul (σ := σ) (δ := δ) (d := 0) ⟨c, 0, 0, 0, 0, by simp, by simp⟩ h

variable (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) (hf : ∀ e : K, e ^ 3 + a * e + b ≠ 0)
include h2 h3 ha hb hf

omit h3 hb in
theorem disc_ne : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 := fun h => hf (-3 * b / (2 * a)) (by
  field_simp
  linear_combination -b * h)

omit h2 h3 ha hb hf in
theorem dvd_parts {P p q : K[X]} : ofX a b P ∣ ofX a b p + ofX a b q * fnY a b ↔ P ∣ p ∧ P ∣ q := by
  constructor
  · rintro ⟨r, e⟩
    obtain ⟨r₀, r₁, rfl⟩ := exists_parts r
    obtain ⟨e₀, e₁⟩ := parts_eq_zero (a := a) (b := b) (p := p - P * r₀) (q := q - P * r₁)
      (by simp only [map_sub, map_mul]; linear_combination e)
    exact ⟨⟨_, sub_eq_zero.1 e₀⟩, _, sub_eq_zero.1 e₁⟩
  · rintro ⟨⟨r₀, rfl⟩, r₁, rfl⟩
    exact ⟨ofX a b r₀ + ofX a b r₁ * fnY a b, by simp only [map_mul]; ring⟩

omit h2 h3 ha hb hf in
theorem dvd_ofX {P p : K[X]} (h : ofX a b P ∣ ofX a b p) : P ∣ p := (dvd_parts (q := 0).1 (by simpa using h)).1

omit h3 ha hb hf in
theorem n_dvd_iff {p q : K[X]} : n ∣ ofX a b p + ofX a b q * fnY a b ↔ X ^ 3 + C a * X + C b ∣ p := by
  have hy := fnY_sq (a := a) (b := b)
  have u : ι 2⁻¹ * n = fnY a b := by
    rw [fnN, ← mul_assoc, show (2 : Fn a b) = ι 2 from (map_ofNat _ 2).symm, ← map_mul, inv_mul_cancel₀ h2, map_one, one_mul]
  constructor
  · rintro ⟨r, e⟩
    obtain ⟨r₀, r₁, rfl⟩ := exists_parts r
    exact ⟨_, sub_eq_zero.1 (parts_eq_zero (a := a) (b := b) (p := p - (X ^ 3 + C a * X + C b) * (2 * r₁))
      (q := q - 2 * r₀) (by
        rw [fnN] at e
        rw [map_sub, map_sub, map_mul, ← hy, map_mul, map_mul, map_ofNat]; linear_combination e)).1⟩
  · rintro ⟨r, rfl⟩
    exact ⟨ι 2⁻¹ * (fnY a b * ofX a b r + ofX a b q), by
      rw [map_mul, ← hy]; linear_combination -(fnY a b * ofX a b r + ofX a b q) * u⟩

omit h3 ha hb in
theorem prime_n' : Prime n := by
  have d : (X ^ 3 + C a * X + C b : K[X]).natDegree = 3 := by compute_degree!
  have pr : Prime (X ^ 3 + C a * X + C b : K[X]) := (irreducible_of_degree_le_three_of_not_isRoot (by rw [d]; decide)
    fun e he => hf e (by simpa using he)).prime
  refine ⟨fnN_ne_zero h2, fun hu => ?_, fun g g' h => ?_⟩
  · exact one_ne_zero (of_n_dvd h2 (a := a) (b := b) hu.dvd (by rw [← map_one (algebraMap K _), pole_algebraMap]; omega))
  · obtain ⟨p, q, rfl⟩ := exists_parts g
    obtain ⟨p', q', rfl⟩ := exists_parts g'
    rw [show (ofX a b p + ofX a b q * fnY a b) * (ofX a b p' + ofX a b q' * fnY a b)
      = ofX a b (p * p' + (X ^ 3 + C a * X + C b) * (q * q')) + ofX a b (p * q' + q * p') * fnY a b by
        rw [map_add, map_mul (ofX a b) (_ + _), ← fnY_sq]; simp only [map_add, map_mul]; ring, n_dvd_iff h2,
      dvd_add_left (dvd_mul_right _ _)] at h
    exact (pr.dvd_or_dvd h).imp (n_dvd_iff h2).2 (n_dvd_iff h2).2

theorem prime_n : Prime n := prime_n' h2 hf

omit h2 h3 ha hb hf in
theorem cpow {u v : Fn a b} (h : IsCoprime u v) (k : ℕ) : IsCoprime u (v ^ k) := h.pow_right

omit h2 h3 hb hf in
theorem coprime_l_x' : IsCoprime l x := ⟨ι a⁻¹, -(3 * ι a⁻¹ * x), by
  have : ι a⁻¹ * ι a = 1 := by rw [← map_mul, inv_mul_cancel₀ ha, map_one]
  rw [fnL]; linear_combination this⟩

omit h3 hb in
theorem coprime_l_n' : IsCoprime l n := by
  have u : ι (4 * (4 * a ^ 3 + 27 * b ^ 2))⁻¹ * ι (4 * (4 * a ^ 3 + 27 * b ^ 2)) = 1 := by
    rw [← map_mul, inv_mul_cancel₀ (mul_ne_zero (by rw [show (4 : K) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2)
      (disc_ne h2 ha hf)), map_one]
  exact ⟨ι (4 * (4 * a ^ 3 + 27 * b ^ 2))⁻¹ * (4 * (6 * ι a * x ^ 2 - 9 * ι b * x + 4 * ι a ^ 2)),
    -(ι (4 * (4 * a ^ 3 + 27 * b ^ 2))⁻¹ * (18 * ι a * x - 27 * ι b) * n), by
      generalize (4 * (4 * a ^ 3 + 27 * b ^ 2))⁻¹ = v at u ⊢
      simp only [fnL, map_add, map_mul, map_pow, map_ofNat] at u ⊢
      linear_combination u - ι v * (18 * ι a * x - 27 * ι b) * fnN_sq (a := a) (b := b)⟩

theorem l_dvd_of_dvd_pow {σ : Fn a b} {k : ℕ} (h : l ∣ σ ^ k) : l ∣ σ := by
  obtain ⟨p, q, e⟩ := exists_parts σ
  have el : l = ofX a b (C 3 * X ^ 2 + C a) := by simp only [fnL, map_add, map_mul, map_pow, ofX_C, ofX_X, map_ofNat]
  have hy := fnY_sq (a := a) (b := b)
  have rad : IsRadical (C 3 * X ^ 2 + C a : K[X]) := (Separable.squarefree ⟨C a⁻¹, -(C (2 * a)⁻¹ * X), by
    have u₁ : (C a⁻¹ : K[X]) * C a = 1 := by rw [← map_mul, inv_mul_cancel₀ ha, map_one]
    have u₂ : (C (2 * a)⁻¹ : K[X]) * 2 = C a⁻¹ := by
      rw [show (2 : K[X]) = C 2 from rfl, ← map_mul]; congr 1; field_simp
    simp only [derivative_add, derivative_mul, derivative_C, derivative_X_pow, map_ofNat, derivative_ofNat, map_natCast]
    push_cast
    linear_combination u₁ - 3 * X ^ 2 * u₂⟩).isRadical
  obtain ⟨N, hN⟩ : ∃ N, N = p ^ 2 - q ^ 2 * (X ^ 3 + C a * X + C b) := ⟨_, rfl⟩
  have eN : ofX a b N = σ * (ofX a b p - ofX a b q * fnY a b) := by
    rw [hN, map_sub, map_mul, ← hy, map_pow, map_pow, e]; ring
  have dN : C 3 * X ^ 2 + C a ∣ N := rad k N (dvd_ofX (a := a) (b := b) (by
    rw [← el, map_pow, eN, mul_pow]; exact h.mul_right _))
  have step : ∀ j, l ∣ σ * ofX a b (2 * p) ^ j - σ ^ (j + 1) := fun j => by
    induction j with
    | zero => simp
    | succ j ih =>
      have : σ * ofX a b (2 * p) ^ (j + 1) - σ ^ (j + 1 + 1)
          = (σ * ofX a b (2 * p) ^ j - σ ^ (j + 1)) * ofX a b (2 * p) + σ ^ j * ofX a b N := by
        rw [eN, map_mul, map_ofNat]; linear_combination -(σ ^ (j + 1)) * e
      rw [this]
      exact dvd_add (ih.mul_right _) ((el ▸ map_dvd (ofX a b) dN).mul_left _)
  have d₁ : l ∣ σ * ofX a b (2 * p) ^ k := by
    have := dvd_add (step k) (pow_succ σ k ▸ h.mul_right σ)
    rwa [sub_add_cancel] at this
  rw [e, el, show (ofX a b p + ofX a b q * fnY a b) * ofX a b (2 * p) ^ k = ofX a b (p * (2 * p) ^ k)
    + ofX a b (q * (2 * p) ^ k) * fnY a b by simp only [map_mul, map_pow]; ring, dvd_parts] at d₁
  have dp : C 3 * X ^ 2 + C a ∣ p := rad (k + 1) p (by
    have := d₁.1.mul_left (C 2⁻¹ ^ k)
    rwa [show C 2⁻¹ ^ k * (p * (2 * p) ^ k) = (C 2⁻¹ * C (2 : K)) ^ k * p ^ (k + 1) by rw [map_ofNat]; ring, ← map_mul,
      inv_mul_cancel₀ h2, map_one, one_pow, one_mul] at this)
  have dq : l ∣ ofX a b (q ^ 2) := (cpow (coprime_l_n' h2 ha hf) 2).dvd_of_dvd_mul_right (by
    have h₁ : l ∣ ofX a b (p ^ 2 - N) := el ▸ map_dvd (ofX a b) (dvd_sub (dp.pow two_ne_zero) dN)
    rw [hN, sub_sub_cancel, map_mul, ← hy] at h₁
    rw [fnN, mul_pow, mul_left_comm]; exact h₁.mul_left _)
  rw [e, el, dvd_parts]
  exact ⟨dp, rad 2 q (dvd_ofX (el ▸ dq))⟩

theorem coprime_l_x : IsCoprime l x := coprime_l_x' ha
theorem coprime_l_n : IsCoprime l n := coprime_l_n' h2 ha hf

omit h2 h3 ha hb hf in
theorem coprime_ι {c : K} (hc : c ≠ 0) (g : Fn a b) : IsCoprime g (ι c) :=
  ⟨0, ι c⁻¹, by rw [zero_mul, zero_add, ← map_mul, inv_mul_cancel₀ hc, map_one]⟩

theorem coprime_l_phi : IsCoprime l φ := by
  have := (((coprime_ι (neg_ne_zero.2 h2) l).mul_right (coprime_l_x' ha)).mul_right
    (cpow (coprime_l_n' h2 ha hf) 2)).add_mul_left_right l
  rwa [show ι (-2) * x * n ^ 2 + l * l = φ by rw [phi_eq, map_neg, map_ofNat]; ring] at this

theorem coprime_l_nu : IsCoprime l ν := by
  have := (cpow (coprime_l_n' h2 ha hf) 4).add_mul_left_right (2 * l ^ 2 - 6 * x * n ^ 2)
  rwa [show n ^ 4 + l * (2 * l ^ 2 - 6 * x * n ^ 2) = ν by rw [nu_eq]; ring] at this

theorem coprime_l_lam : IsCoprime l lam := by
  have := (((coprime_ι (mul_ne_zero h3 h3) l).mul_right (cpow (coprime_l_x' ha) 2)).mul_right
    (cpow (coprime_l_n' h2 ha hf) 4)).add_mul_left_right (3 * l ^ 3 - 12 * x * l * n ^ 2 + n ^ 4)
  rwa [show ι (3 * 3) * x ^ 2 * n ^ 4 + l * (3 * l ^ 3 - 12 * x * l * n ^ 2 + n ^ 4) = lam by
    rw [lam_eq, phi_eq, map_mul, map_ofNat, fnL]; ring] at this

theorem coprime_x_phi : IsCoprime x φ := by
  have := (coprime_ι (pow_ne_zero 2 ha) x).add_mul_left_right (x ^ 3 - 2 * ι a * x - 8 * ι b)
  rwa [show ι (a ^ 2) + x * (x ^ 3 - 2 * ι a * x - 8 * ι b) = φ by
    simp only [dX, map_add, map_sub, map_mul, map_pow, ofX_C, ofX_X, map_ofNat]; ring] at this

omit h2 h3 ha hb hf in
theorem eq_smul_of_dvd {g σ : Fn a b} (h : g ∣ σ) (hp : pole σ ≤ pole g + 1) : ∃ c : K, σ = ι c * g := by
  obtain ⟨r, rfl⟩ := h
  by_cases h0 : g * r = 0
  · exact ⟨0, by simp [h0]⟩
  rw [pole_mul (left_ne_zero_of_mul h0) (right_ne_zero_of_mul h0)] at hp
  obtain ⟨p, q, e, z⟩ := of_pole_le_two (t := r) (by omega)
  exact ⟨p, by rw [e, z (by omega)]; simp [mul_comm]⟩

/-- A function that `n` divides and whose pole has order below five is a multiple of `n` by a constant. -/
theorem eq_smul_n {σ : Fn a b} (h : n ∣ σ) (hp : pole σ ≤ 4) : ∃ c : K, σ = ι c * n :=
  eq_smul_of_dvd h (by rw [pole_fnN h2]; omega)

theorem eq_smul_l {σ : Fn a b} (h : l ∣ σ) (hp : pole σ ≤ 4) : ∃ c : K, σ = ι c * l :=
  eq_smul_of_dvd h (by rw [pole_fnL h3]; omega)

omit h3 ha hb in
theorem coprime_of_not_n_dvd {g : Fn a b} (h : ¬n ∣ g) : IsCoprime g n := by
  obtain ⟨p, q, rfl⟩ := exists_parts g
  have d : (X ^ 3 + C a * X + C b : K[X]).natDegree = 3 := by compute_degree!
  have ir : Irreducible (X ^ 3 + C a * X + C b : K[X]) := irreducible_of_degree_le_three_of_not_isRoot (by rw [d]; decide)
    fun e he => hf e (by simpa using he)
  obtain ⟨u, v, e⟩ := (ir.coprime_iff_not_dvd).2 fun h' => h ((n_dvd_iff h2).2 h')
  have e' := congrArg (ofX a b) e
  rw [map_add, map_mul, map_mul, ← fnY_sq, map_one] at e'
  have w : ι 2⁻¹ * 2 = 1 := by
    rw [show (2 : Fn a b) = ι 2 from (map_ofNat _ 2).symm, ← map_mul, inv_mul_cancel₀ h2, map_one]
  exact ⟨ofX a b v, ι 2⁻¹ * (ofX a b u * fnY a b - ofX a b v * ofX a b q), by
    rw [fnN]; linear_combination e' + (ofX a b u * fnY a b - ofX a b v * ofX a b q) * fnY a b * w⟩

omit h2 h3 ha hb hf in
theorem coeff_of_X_pow_dvd {G : K[X]} {i j : ℕ} (h : X ^ i ∣ G) (hj : j < i) : G.coeff j = 0 := X_pow_dvd_iff.1 h j hj

omit h3 hb in
theorem not_dvd_poly {c r : K} (hr : r = -c / 2) {G : K[X]} (hG : G = dX a b - C c * (C 4 * (X ^ 3 + C a * X + C b)))
    {i e : ℕ} (d₄ : G ∣ X ^ i * (X - C r) ^ e) : False := by
  have dG : G.natDegree = 4 := by rw [hG, dX]; compute_degree!
  obtain ⟨G₁, G₂, h₁, h₂, e'⟩ := exists_dvd_and_dvd_of_dvd_mul d₄
  obtain ⟨α, -, a₁⟩ := (dvd_prime_pow prime_X _).1 h₁
  obtain ⟨β, -, a₂⟩ := (dvd_prime_pow (prime_X_sub_C r) _).1 h₂
  have as : Associated G (X ^ α * (X - C r) ^ β) := by rw [e']; exact a₁.mul_mul a₂
  have deg := natDegree_eq_of_degree_eq (degree_eq_degree_of_associated as)
  rw [dG, natDegree_mul (pow_ne_zero _ X_ne_zero) (pow_ne_zero _ (X_sub_C_ne_zero r)), natDegree_pow, natDegree_pow,
    natDegree_X, natDegree_X_sub_C] at deg
  rcases (by omega : 3 ≤ α ∨ 2 ≤ β) with h' | h'
  · have := coeff_of_X_pow_dvd (((pow_dvd_pow X h').trans (dvd_mul_right _ _)).trans as.symm.dvd) (j := 2) (by omega)
    rw [show G = C (a ^ 2 - 4 * c * b) + C (-(8 * b) - 4 * c * a) * X ^ 1 + C (-(2 * a)) * X ^ 2 + C (-(4 * c)) * X ^ 3
      + C 1 * X ^ 4 by simp only [hG, dX, map_sub, map_mul, map_pow, map_neg, map_one, map_ofNat]; ring] at this
    simp only [coeff_add, coeff_C_mul_X_pow, coeff_C, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, if_false, if_true,
      Nat.reduceEqDiff] at this
    exact mul_ne_zero h2 ha (by linear_combination -this)
  · have d₅ : (X - C r) ^ 2 ∣ G := ((pow_dvd_pow _ h').trans (dvd_mul_left _ _)).trans as.symm.dvd
    have eP : G = (C 3 * X ^ 2 + C a) ^ 2 - (X - C r) * (C 8 * (X ^ 3 + C a * X + C b)) := by
      have : (C c : K[X]) = -2 * C r := by
        rw [show (-2 : K[X]) = C (-2) by rw [map_neg, map_ofNat], ← map_mul, hr]; congr 1; field_simp
      simp only [hG, dX, this, map_mul, map_pow, map_ofNat]; ring
    have d₆ : X - C r ∣ C 3 * X ^ 2 + C a := (prime_X_sub_C r).dvd_of_dvd_pow (show _ ∣ _ ^ 2 by
      have := dvd_add ((dvd_pow_self _ two_ne_zero).trans d₅) (dvd_mul_right (X - C r) (C 8 * (X ^ 3 + C a * X + C b)))
      rwa [eP, sub_add_cancel] at this)
    have d₇ := dvd_sub (pow_dvd_pow_of_dvd d₆ 2) d₅
    rw [eP, sub_sub_cancel, pow_two, mul_dvd_mul_iff_left (X_sub_C_ne_zero r), dvd_iff_isRoot] at d₇
    have h8 : (8 : K) ≠ 0 := by rw [show (8 : K) = 2 * 2 * 2 by norm_num]; exact mul_ne_zero (mul_ne_zero h2 h2) h2
    exact hf r (by simpa [h8] using d₇)

/-- (G) -/
theorem not_dvd_mon (c : K) (i j e : ℕ) : ¬(φ - ι c * f) ∣ x ^ i * n ^ j * l ^ e := fun h => by
  have hΔ := disc_ne h2 ha hf
  have cn : IsCoprime (φ - ι c * f) n := coprime_of_not_n_dvd h2 hf fun hn => one_ne_zero
    (not_n_dvd_phi h2 hΔ (c := 1) (k := -c) (by rw [map_one, map_neg, one_mul, neg_mul, ← sub_eq_add_neg]; exact hn))
  obtain ⟨r, hr⟩ : ∃ r : K, r = -c / 2 := ⟨_, rfl⟩
  have hc : ι c = -2 * ι r := by
    rw [show (-2 : Fn a b) = ι (-2) by rw [map_neg, map_ofNat], ← map_mul, hr]; congr 1; field_simp
  have eg : φ - ι c * f = l ^ 2 - 2 * (x - ι r) * n ^ 2 := by rw [phi_eq, ← fnN_sq', hc]; ring
  have d₁ : (φ - ι c * f) ∣ x ^ i * l ^ e := (cpow cn j).dvd_of_dvd_mul_right (by rwa [mul_right_comm])
  have d₂ : (φ - ι c * f) ∣ (l ^ 2) ^ e - (2 * (x - ι r) * n ^ 2) ^ e := by
    rw [eg]; exact sub_dvd_pow_sub_pow _ _ e
  have d₃ : (φ - ι c * f) ∣ x ^ i * (x - ι r) ^ e := by
    have := dvd_sub (d₁.mul_right (l ^ e)) (d₂.mul_left (x ^ i))
    rw [show x ^ i * l ^ e * l ^ e - x ^ i * ((l ^ 2) ^ e - (2 * (x - ι r) * n ^ 2) ^ e)
      = x ^ i * (x - ι r) ^ e * (ι 2 * n ^ 2) ^ e by rw [map_ofNat]; simp only [mul_pow, ← pow_mul]; ring] at this
    exact (cpow ((coprime_ι h2 _).mul_right (cpow cn 2)) e).dvd_of_dvd_mul_right this
  obtain ⟨G, hG⟩ : ∃ G : K[X], G = dX a b - C c * (C 4 * (X ^ 3 + C a * X + C b)) := ⟨_, rfl⟩
  have eG : φ - ι c * f = ofX a b G := by simp only [hG, fnF, map_sub, map_add, map_mul, map_pow, ofX_C, ofX_X, map_ofNat]
  refine not_dvd_poly h2 ha hf hr hG (i := i) (e := e) (dvd_ofX (a := a) (b := b) ?_)
  rw [← eG, map_mul, map_pow, map_pow, map_sub, ofX_C]
  exact d₃

omit h2 h3 ha hb hf in
theorem dvd_of_mon {σ θ : Fn a b} (hσ : σ ≠ 0) (hθ : θ ≠ 0) {δ k : ℕ} (hδ : 1 ≤ δ) {c : K} (hc : c ≠ 0)
    (h : Mon σ δ (k * δ) (ι c * (θ * σ ^ k))) : ∃ i j e, θ ∣ x ^ i * n ^ j * l ^ e := by
  obtain ⟨c', i, j, e, r, hr, h⟩ := h
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_mul_le_mul_right hr hδ)
  have e₁ : ι c * σ ^ k * θ = x ^ i * n ^ j * l ^ e * ι c' := mul_left_cancel₀ (pow_ne_zero r hσ) (by
    linear_combination h)
  have c0 : c' ≠ 0 := by
    rintro rfl
    exact mul_ne_zero (mul_ne_zero ((_root_.map_ne_zero (algebraMap K (Fn a b))).2 hc) (pow_ne_zero k hσ)) hθ (by simpa using e₁)
  exact ⟨i, j, e, (coprime_ι c0 θ).dvd_of_dvd_mul_right (e₁ ▸ dvd_mul_left _ _)⟩

omit h3 ha hb in
theorem coeff_one_of_dvd {P : K[X]} (hd : 2 ≤ P.natDegree) (hn : ¬n ∣ ofX a b P) (hl : IsCoprime l (ofX a b P))
    {i j e : ℕ} (h : ofX a b P ∣ x ^ i * n ^ j * l ^ e) : P.coeff 1 = 0 := by
  have d₁ := (cpow (coprime_of_not_n_dvd h2 hf hn) j).dvd_of_dvd_mul_right ((cpow hl.symm e).dvd_of_dvd_mul_right h)
  obtain ⟨α, -, as⟩ := (dvd_prime_pow prime_X i).1 (dvd_ofX (a := a) (b := b) (P := P) (p := X ^ i)
    (by rw [map_pow]; exact d₁))
  have deg := natDegree_eq_of_degree_eq (degree_eq_degree_of_associated as)
  rw [natDegree_X_pow] at deg
  exact coeff_of_X_pow_dvd as.symm.dvd (by omega)

/-- (M) -/
theorem not_mon_phi {σ : Fn a b} (hσ : σ ≠ 0) {δ : ℕ} (hδ : 1 ≤ δ) {c k : K}
    (h : Mon σ δ (2 * δ) (ι c * ((φ - ι k * f) * σ ^ 2))) : c = 0 := by
  by_contra hc
  obtain ⟨i, j, e, d⟩ := dvd_of_mon hσ (fun h0 => by
    have := (pole_targets h2 h3 (a := a) (b := b) one_ne_zero (-k)).1
    rw [map_one, map_neg, one_mul, neg_mul, ← sub_eq_add_neg, h0, pole_zero] at this
    omega) hδ hc h
  exact not_dvd_mon h2 h3 ha hb hf k i j e d

theorem not_mon_nu {σ : Fn a b} (hσ : σ ≠ 0) {δ : ℕ} (hδ : 1 ≤ δ) {c : K}
    (h : Mon σ δ (3 * δ) (ι c * (ν * σ ^ 3))) : c = 0 := by
  by_contra hc
  obtain ⟨i, j, e, d⟩ := dvd_of_mon hσ (dN_ne_zero h2) hδ hc h
  have := coeff_one_of_dvd h2 hf (by rw [show (dN a b).natDegree = 6 by rw [dN]; compute_degree!]; omega)
    (fun hn => one_ne_zero (not_n_dvd_nu h2 (disc_ne h2 ha hf) (c := 1) (by simpa using hn)))
    (coprime_l_nu h2 h3 ha hb hf) d
  simp only [dN, coeff_add, coeff_sub, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C] at this
  exact one_ne_zero (cancel h2 h3 ha hb 3 0 1 1 (v := 1) (by
    simp only [OfNat.one_ne_ofNat, one_ne_zero, if_false, if_true] at this; linear_combination this))

theorem not_mon_lam {σ : Fn a b} (hσ : σ ≠ 0) {δ : ℕ} (hδ : 1 ≤ δ) {c : K}
    (h : Mon σ δ (4 * δ) (ι c * (lam * σ ^ 4))) : c = 0 := by
  by_contra hc
  obtain ⟨i, j, e, d⟩ := dvd_of_mon hσ (dL_ne_zero h3) hδ hc h
  have := coeff_one_of_dvd h2 hf (by rw [show (dL a b).natDegree = 8 by rw [dL]; compute_degree!]; omega)
    (fun hn => one_ne_zero (not_n_dvd_lam h2 h3 (disc_ne h2 ha hf) (c := 1) (by simpa using hn)))
    (coprime_l_lam h2 h3 ha hb hf) d
  simp only [dL, coeff_add, coeff_sub, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C] at this
  exact one_ne_zero (cancel h2 h3 ha hb 4 0 2 1 (v := 1) (by
    simp only [OfNat.one_ne_ofNat, one_ne_zero, if_false, if_true] at this; linear_combination -this))

omit h3 ha hb hf in
/-- A polynomial of even degree that is a square of a quotient of functions, up to a constant, is a square of a polynomial. -/
theorem sq_of_sq {P : K[X]} {d : ℕ} (hP : P.natDegree = 2 * d) (P0 : P ≠ 0) {t w : Fn a b} {g c : K} (ht : t ≠ 0)
    (hg : g ≠ 0) (e : ι g * t ^ 2 * ofX a b P = ι c * w ^ 2) : ∃ r : K[X], r.natDegree = d ∧ C g * P = C c * r ^ 2 := by
  obtain ⟨t₀, t₁, rfl⟩ := exists_parts t
  obtain ⟨F, hF⟩ : ∃ F : K[X], F = X ^ 3 + C a * X + C b := ⟨_, rfl⟩
  have dF : F.natDegree = 3 := by rw [hF]; compute_degree!
  have hy : fnY a b ^ 2 = ofX a b F := hF ▸ fnY_sq
  obtain ⟨p, q, hw⟩ := exists_parts (w * (ofX a b t₀ - ofX a b t₁ * fnY a b))
  have hs : t₀ ^ 2 - t₁ ^ 2 * F ≠ 0 := fun h0 => by
    have : (ofX a b t₀ + ofX a b t₁ * fnY a b) * (ofX a b t₀ + ofX a b (-t₁) * fnY a b) = 0 := by
      have := congrArg (ofX a b) h0
      simp only [map_sub, map_mul, map_pow, map_zero, map_neg] at this ⊢
      linear_combination this - ofX a b t₁ ^ 2 * hy
    obtain ⟨h₀, h₁⟩ := parts_eq_zero ((mul_eq_zero.1 this).resolve_left ht)
    exact ht (by rw [h₀, neg_eq_zero.1 h₁]; simp)
  generalize hS : t₀ ^ 2 - t₁ ^ 2 * F = s at hs
  obtain ⟨e₀, e₁⟩ := parts_eq_zero (a := a) (b := b) (p := C g * s ^ 2 * P - C c * (p ^ 2 + q ^ 2 * F))
    (q := -(C c * (2 * p * q))) (by
      simp only [← hS, map_sub, map_add, map_mul, map_pow, map_neg, map_ofNat, ofX_C, ← hy]
      linear_combination (ofX a b t₀ - ofX a b t₁ * fnY a b) ^ 2 * e
        + ι c * (w * (ofX a b t₀ - ofX a b t₁ * fnY a b) + (ofX a b p + ofX a b q * fnY a b)) * hw)
  have hl : C g * s ^ 2 * P ≠ 0 := mul_ne_zero (mul_ne_zero (C_ne_zero.2 hg) (pow_ne_zero 2 hs)) P0
  have hc : c ≠ 0 := by rintro rfl; exact hl (by simpa using e₀)
  have two : (2 : K[X]) ≠ 0 := fun h => h2 (C_eq_zero.1 (by rwa [map_ofNat]))
  have dl : (C g * s ^ 2 * P).natDegree = 2 * s.natDegree + 2 * d := by
    rw [natDegree_mul (left_ne_zero_of_mul hl) (right_ne_zero_of_mul hl), natDegree_C_mul hg, natDegree_pow, hP]
  rcases mul_eq_zero.1 ((mul_eq_zero.1 (neg_eq_zero.1 e₁)).resolve_left (C_ne_zero.2 hc)) with h | rfl
  · obtain rfl := (mul_eq_zero.1 h).resolve_left two
    have e₂ : C g * s ^ 2 * P = C c * (q ^ 2 * F) := by linear_combination e₀
    have hq : q ^ 2 * F ≠ 0 := right_ne_zero_of_mul (e₂ ▸ hl)
    rw [e₂, natDegree_C_mul hc, natDegree_mul (left_ne_zero_of_mul hq) (right_ne_zero_of_mul hq), natDegree_pow,
      dF] at dl
    omega
  · obtain ⟨r, rfl⟩ : s ∣ p := (IsIntegrallyClosed.pow_dvd_pow_iff two_ne_zero).1 ⟨C (c⁻¹ * g) * P, by
      have : (C c⁻¹ : K[X]) * C c = 1 := by rw [← map_mul, inv_mul_cancel₀ hc, map_one]
      rw [map_mul]
      linear_combination (-C c⁻¹) * e₀ - p ^ 2 * this⟩
    have e₂ : C g * P = C c * r ^ 2 := mul_left_cancel₀ (pow_ne_zero 2 hs) (by linear_combination e₀)
    have := congrArg natDegree e₂
    rw [natDegree_C_mul hg, natDegree_C_mul hc, natDegree_pow, hP] at this
    exact ⟨r, by omega, e₂⟩

/-- (S) -/
theorem phi_sub_ne_sq {t w : Fn a b} {g k c : K} (ht : t ≠ 0) (e : ι g * t ^ 2 * (φ - ι k * f) = ι c * w ^ 2) :
    g = 0 := by
  by_contra hg
  obtain ⟨G, hG⟩ : ∃ G : K[X], G = dX a b - C k * (C 4 * (X ^ 3 + C a * X + C b)) := ⟨_, rfl⟩
  have eG : φ - ι k * f = ofX a b G := by simp only [hG, fnF, map_sub, map_add, map_mul, map_pow, ofX_C, ofX_X, map_ofNat]
  have dG : G.natDegree = 2 * 2 := by rw [hG, dX]; compute_degree!
  obtain ⟨r, dr, e₂⟩ := sq_of_sq h2 dG (by rintro rfl; simp at dG) ht hg (eG ▸ e)
  rw [TopForms.eq_quadratic dr.le] at e₂
  generalize r.coeff 0 = r₀, r.coeff 1 = r₁, r.coeff 2 = r₂ at e₂
  have e' := congrArg (ofX a b) e₂
  obtain ⟨-, e1, e2, e3, e4, -⟩ := coeffs (a := a) (b := b) h2 (g * (a ^ 2 - 4 * b * k) - c * r₀ ^ 2)
    (-(8 * b + 4 * a * k) * g - 2 * c * r₀ * r₁) (-2 * a * g - c * (r₁ ^ 2 + 2 * r₀ * r₂)) (-4 * k * g - 2 * c * r₁ * r₂)
    (g - c * r₂ ^ 2) 0 0 0 0 0 0 0 0 0 0 0 (by
      simp only [hG, dX, ofX_C, ofX_X, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_zero] at e' ⊢
      linear_combination e')
  have h₂ : c * r₂ ≠ 0 := fun h0 => hg (by linear_combination e4 + r₂ * h0)
  have k₁ : r₁ = -2 * k * r₂ := mul_left_cancel₀ (mul_ne_zero h2 h₂) (by linear_combination -e3 - 4 * k * e4)
  have k₀ : r₀ = -(a + 2 * k ^ 2) * r₂ := mul_left_cancel₀ (mul_ne_zero h2 h₂) (by
    rw [k₁] at e2; linear_combination -e2 - 2 * a * e4)
  rw [k₀, k₁] at e1
  exact hf k (mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 3 h2) hg) (by
    linear_combination -e1 + 4 * k * (a + 2 * k ^ 2) * e4))

theorem lam_ne_sq' {t w : Fn a b} {g c : K} (ht : t ≠ 0) (e : ι g * t ^ 2 * lam = ι c * w ^ 2) : g = 0 := by
  by_contra hg
  have dG : (dL a b).natDegree = 2 * 4 := by rw [dL]; compute_degree!
  obtain ⟨r, dr, e₂⟩ := sq_of_sq h2 dG (fun h0 => by simp [h0] at dG) ht hg e
  obtain ⟨r₀, r₁, r₂, r₃, r₄, rfl⟩ : ∃ r₀ r₁ r₂ r₃ r₄, r = C r₀ + C r₁ * X + C r₂ * X ^ 2 + C r₃ * X ^ 3 + C r₄ * X ^ 4 :=
    ⟨r.coeff 0, r.coeff 1, r.coeff 2, r.coeff 3, r.coeff 4, by
      conv_lhs => rw [as_sum_range_C_mul_X_pow' r (show r.natDegree < 5 by omega)]
      simp [Finset.sum_range_succ]⟩
  have e' := congrArg (ofX a b) e₂
  obtain ⟨-, -, e2, -, e4, e5, e6, e7, e8, -⟩ := coeffs (a := a) (b := b) h2 (g * (3 * a ^ 4 + 16 * a * b ^ 2) - c * r₀ ^ 2)
    (-16 * a ^ 2 * b * g - 2 * c * r₀ * r₁) ((4 * a ^ 3 + 192 * b ^ 2) * g - c * (r₁ ^ 2 + 2 * r₀ * r₂))
    (128 * a * b * g - 2 * c * (r₀ * r₃ + r₁ * r₂)) (50 * a ^ 2 * g - c * (r₂ ^ 2 + 2 * r₁ * r₃ + 2 * r₀ * r₄))
    (-48 * b * g - 2 * c * (r₁ * r₄ + r₂ * r₃)) (4 * a * g - c * (r₃ ^ 2 + 2 * r₂ * r₄)) (-2 * c * r₃ * r₄)
    (3 * g - c * r₄ ^ 2) 0 0 0 0 0 0 0 (by
      simp only [dL, ofX_C, ofX_X, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_zero] at e' ⊢
      linear_combination e')
  have h₄ : c * r₄ ≠ 0 := fun h0 => mul_ne_zero h3 hg (by linear_combination e8 + r₄ * h0)
  obtain rfl : r₃ = 0 := mul_left_cancel₀ (mul_ne_zero h2 h₄) (by linear_combination -e7)
  have k₂ : 3 * r₂ = 2 * a * r₄ := mul_left_cancel₀ (mul_ne_zero h2 h₄) (by linear_combination -3 * e6 + 4 * a * e8)
  have k₁ : r₁ = -8 * b * r₄ := mul_left_cancel₀ (mul_ne_zero h2 h₄) (by linear_combination -e5 - 16 * b * e8)
  have k₀ : 9 * r₀ = 73 * a ^ 2 * r₄ := mul_left_cancel₀ (mul_ne_zero h2 h₄) (by
    linear_combination -9 * e4 + 150 * a ^ 2 * e8 - c * (3 * r₂ + 2 * a * r₄) * k₂)
  subst k₁
  exact hg (cancel h2 h3 ha hb 8 1 3 0 (by
    linear_combination -27 * e2 - 2 * c * (3 * r₂) * k₀ - 2 * c * 73 * a ^ 2 * r₄ * k₂
      + (1728 * b ^ 2 + 292 * a ^ 3) * e8))

/-- (Q) -/
theorem quadratic_form {σ h : Fn a b} (hσ : σ ≠ 0) {c A B C : K} (hc : c ≠ 0)
    (e : ι c * (φ * σ ^ 2) = ι A * (n * σ) ^ 2 + ι B * (n * σ) * h + ι C * h ^ 2) :
    ∃ (σ' : Fn a b) (k : K), σ = n * σ' ∧ ι B * h = ι c * σ' * (φ - ι k * f) := by
  have inv : ∀ {u : K}, u ≠ 0 → ∀ v, ι u * ι (v / u) = ι v := fun hu v => by rw [← map_mul, mul_div_cancel₀ _ hu]
  by_cases hC : C = 0
  swap
  · have n0 : 2 * 2 * C * c ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero h2 h2) hC) hc
    refine absurd (phi_sub_ne_sq h2 h3 ha hb hf (k := (4 * A * C - B ^ 2) / (2 * 2 * C * c)) (c := 1)
      (w := 2 * ι C * h + ι B * (n * σ)) hσ ?_) n0
    have := inv n0 (4 * A * C - B ^ 2)
    generalize (4 * A * C - B ^ 2) / (2 * 2 * C * c) = k at this ⊢
    simp only [map_mul, map_sub, map_pow, map_ofNat, map_one] at this ⊢
    rw [← fnN_sq']
    linear_combination 4 * ι C * e - σ ^ 2 * n ^ 2 * this
  rw [hC, map_zero, zero_mul, add_zero] at e
  have e₁ : ι c * φ * σ = n * (ι A * n * σ + ι B * h) := mul_left_cancel₀ hσ (by linear_combination e)
  obtain ⟨σ', rfl⟩ := ((prime_n' h2 hf).dvd_or_dvd (e₁ ▸ dvd_mul_right n _)).resolve_left fun hn =>
    hc (not_n_dvd_phi h2 (disc_ne h2 ha hf) (k := 0) (by simpa using hn))
  refine ⟨σ', A / c, rfl, mul_left_cancel₀ (fnN_ne_zero h2) ?_⟩
  rw [← fnN_sq']
  linear_combination -e₁ + n ^ 3 * σ' * inv hc A

end NistP.LowerBound.OnCurve
