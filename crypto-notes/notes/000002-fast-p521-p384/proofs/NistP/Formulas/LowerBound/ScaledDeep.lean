import NistP.Formulas.LowerBound.ScaledSteps

/-!
# One curve, a scale of positive weight: the deep case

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

/-- A monomial in `x, n, l`. -/
def Mon0 (t : Fn a b) : Prop := ∃ (c : K) (i j e : ℕ), t = ι c * x ^ i * n ^ j * l ^ e

theorem Mon.mon0 {σ t : Fn a b} {δ d : ℕ} (h : Mon σ δ d t) (hd : d < δ) : Mon0 t := by
  obtain ⟨c, i, j, e, r, hr, rfl⟩ := h
  obtain rfl : r = 0 := by
    by_contra h0
    have := Nat.mul_le_mul_right δ (Nat.one_le_iff_ne_zero.2 h0)
    omega
  exact ⟨c, i, j, e, by simp⟩

theorem Mon0.mul {t t' : Fn a b} (h : Mon0 t) (h' : Mon0 t') : Mon0 (t * t') := by
  obtain ⟨c, i, j, e, rfl⟩ := h
  obtain ⟨c', i', j', e', rfl⟩ := h'
  exact ⟨c * c', i + i', j + j', e + e', by rw [map_mul]; ring⟩

theorem low0_mon (σ : Fn a b) (δ : ℕ) {g : Pl} (h : g ∈ Low0 a b) : Mon σ δ g.natDegree g.leadingCoeff := by
  obtain ⟨d, c0, c1, c2, c3, c4, c5, e0, e1, e2, e3, e4⟩ := h
  rw [leadingCoeff]
  generalize g.natDegree = i at d ⊢
  interval_cases i
  exacts [⟨c0, 0, 0, 0, 0, by simp, by simp [e0]⟩, ⟨c1, 0, 0, 0, 0, by simp, by simp [e1]⟩,
    ⟨c2, 1, 0, 0, 0, by simp, by simp [e2]⟩, ⟨c3, 0, 1, 0, 0, by simp, by simp [e3]⟩,
    ⟨c4, 0, 0, 1, 0, by simp, by simp [e4]⟩]

/-- The products of two top forms of inputs at the weights five to eight. -/
def Two (d : ℕ) (h : Fn a b) : Prop := ∃ c : K, d = 5 ∧ (h = ι c * l ∨ h = ι c * (x * n)) ∨
  d = 6 ∧ (h = ι c * (x * l) ∨ h = ι c * (n * n)) ∨ d = 7 ∧ h = ι c * (n * l) ∨ d = 8 ∧ h = ι c * (l * l)

theorem two_of_low {u v : Pl} (hu : u ∈ Low0 a b) (hv : v ∈ Low0 a b) (hd : 5 ≤ u.natDegree + v.natDegree) :
    Two (u.natDegree + v.natDegree) (u.leadingCoeff * v.leadingCoeff) := by
  wlog le : u.natDegree ≤ v.natDegree generalizing u v
  · rw [add_comm, mul_comm]; exact this hv hu (by omega) (by omega)
  obtain ⟨du, -, k1, k2, k3, k4, _, -, u1, u2, u3, u4⟩ := hu
  obtain ⟨dv, -, -, -, j3, j4, _, -, -, -, v3, v4⟩ := hv
  rw [mul_zero, add_zero] at u4 v4
  rcases (by omega : u.natDegree = 1 ∧ v.natDegree = 4 ∨ u.natDegree = 2 ∧ v.natDegree = 3 ∨
    u.natDegree = 2 ∧ v.natDegree = 4 ∨ u.natDegree = 3 ∧ v.natDegree = 3 ∨ u.natDegree = 3 ∧ v.natDegree = 4 ∨
    u.natDegree = 4 ∧ v.natDegree = 4) with ⟨d, d'⟩ | ⟨d, d'⟩ | ⟨d, d'⟩ | ⟨d, d'⟩ | ⟨d, d'⟩ | ⟨d, d'⟩ <;>
    rw [lc_eq d, lc_eq d', d, d']
  · exact ⟨k1 * j4, .inl ⟨rfl, .inl (by rw [u1, v4, map_mul]; ring)⟩⟩
  · exact ⟨k2 * j3, .inl ⟨rfl, .inr (by rw [u2, v3, map_mul]; ring)⟩⟩
  · exact ⟨k2 * j4, .inr (.inl ⟨rfl, .inl (by rw [u2, v4, map_mul]; ring)⟩)⟩
  · exact ⟨k3 * j3, .inr (.inl ⟨rfl, .inr (by rw [u3, v3, map_mul]; ring)⟩)⟩
  · exact ⟨k3 * j4, .inr (.inr (.inl ⟨rfl, by rw [u3, v4, map_mul]; ring⟩))⟩
  · exact ⟨k4 * j4, .inr (.inr (.inr ⟨rfl, by rw [u4, v4, map_mul]; ring⟩))⟩

theorem Two.mon0 {d : ℕ} {h : Fn a b} (t : Two d h) : Mon0 h := by
  obtain ⟨c, ⟨-, e | e⟩ | ⟨-, e | e⟩ | ⟨-, e⟩ | ⟨-, e⟩⟩ := t
  exacts [⟨c, 0, 0, 1, by rw [e]; ring⟩, ⟨c, 1, 1, 0, by rw [e]; ring⟩, ⟨c, 1, 0, 1, by rw [e]; ring⟩,
    ⟨c, 0, 2, 0, by rw [e]; ring⟩, ⟨c, 0, 1, 1, by rw [e]; ring⟩, ⟨c, 0, 0, 2, by rw [e]; ring⟩]

theorem Two.le {d : ℕ} {h : Fn a b} (t : Two d h) : d ≤ 8 := by
  obtain ⟨c, ⟨d, -⟩ | ⟨d, -⟩ | ⟨d, -⟩ | ⟨d, -⟩⟩ := t <;> omega

theorem dvd_of_dvd_smul {c : K} (hc : c ≠ 0) {t y : Fn a b} (h : t ∣ ι c * y) : t ∣ y :=
  ((IsUnit.mk0 c hc).map (algebraMap K (Fn a b))).dvd_mul_left.1 h

theorem ι_ne {c : K} (hc : c ≠ 0) : ι c ≠ 0 := (map_ne_zero_iff _ (algebraMap K (Fn a b)).injective).2 hc

theorem pole_smul {c : K} (hc : c ≠ 0) (t : Fn a b) : pole (ι c * t) = pole t := by
  by_cases ht : t = 0
  · rw [ht, mul_zero]
  · rw [pole_mul (ι_ne hc) ht, pole_algebraMap, zero_add]

theorem not_isUnit_of_pole {t : Fn a b} (h : pole t ≠ 0) : ¬IsUnit t := fun hu => by
  obtain ⟨v, hv⟩ := hu.exists_right_inv
  have := pole_mul (left_ne_zero_of_mul_eq_one hv) (right_ne_zero_of_mul_eq_one hv)
  rw [hv, ← map_one (algebraMap K (Fn a b)), pole_algebraMap] at this
  omega

variable (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) (hf : ∀ e : K, e ^ 3 + a * e + b ≠ 0)
include h2 h3 ha hb hf

omit h3 ha hb hf in
theorem even_eq_zero {E O : Fn a b} (hE : E ∈ (ofX a b).range) (hO : O ∈ (ofX a b).range) (h : E + O * n = 0) :
    E = 0 := by
  obtain ⟨P, rfl⟩ := hE
  obtain ⟨Q, rfl⟩ := hO
  rw [(parts_eq_zero (a := a) (b := b) (p := P) (q := 2 * Q) (by
    rw [fnN] at h; simp only [map_mul, map_ofNat]; linear_combination h)).1, map_zero]

theorem not_mon0 {h σ' : Fn a b} (hh : Mon0 h) (c k : K) (hσ : σ' ≠ 0) : ι c * h ≠ σ' * (φ - ι k * f) := fun e => by
  obtain ⟨c', i, j, r, rfl⟩ := hh
  by_cases hc : c * c' = 0
  · have p := (pole_targets h2 h3 (a := a) (b := b) one_ne_zero (-k)).1
    rw [map_one, one_mul, map_neg, neg_mul, ← sub_eq_add_neg] at p
    have : σ' * (φ - ι k * f) = 0 := by
      rw [← e]; linear_combination (x ^ i * n ^ j * l ^ r) * (map_mul (algebraMap K (Fn a b)) c c').symm
        + (x ^ i * n ^ j * l ^ r) * (congrArg (algebraMap K (Fn a b)) hc) + (x ^ i * n ^ j * l ^ r) * map_zero ι
    rw [(mul_eq_zero.1 this).resolve_left hσ, pole_zero] at p
    omega
  · exact not_dvd_mon h2 h3 ha hb hf k i j r (dvd_of_dvd_smul hc ⟨σ', by rw [map_mul]; linear_combination e⟩)

theorem n_dvd_of {c : K} (hc : c ≠ 0) {θ σ : Fn a b} (hθ : ¬n ∣ θ) {k : ℕ} (h : n ∣ ι c * (θ * σ ^ k)) : n ∣ σ :=
  (prime_n h2 h3 ha hb hf).dvd_of_dvd_pow
    (((prime_n h2 h3 ha hb hf).dvd_or_dvd (dvd_of_dvd_smul hc h)).resolve_left hθ)

theorem l_dvd_of {c : K} (hc : c ≠ 0) {θ σ : Fn a b} (hθ : IsCoprime l θ) {k : ℕ} (h : l ∣ ι c * (θ * σ ^ k)) : l ∣ σ :=
  l_dvd_of_dvd_pow h2 h3 ha hb hf (hθ.dvd_of_dvd_mul_left (dvd_of_dvd_smul hc h))

theorem n_not_dvd_phi : ¬n ∣ φ := fun h => one_ne_zero (not_n_dvd_phi h2 (disc_ne h2 ha hf) (c := 1) (k := 0)
  (by simpa using h))

theorem n_not_dvd_nu : ¬n ∣ ν := fun h => one_ne_zero (not_n_dvd_nu h2 (disc_ne h2 ha hf) (c := 1)
  (by simpa using h))

/-- Near a zero of `l` the function `n` is constant to first order. -/
theorem l_dvd_of_sq {c C : K} (hc : c ≠ 0) {y : Fn a b} (h : l ^ 2 ∣ y * (ι c * ν - ι C * n ^ 3)) : l ∣ y := by
  obtain ⟨n₀, rfl⟩ : ∃ n₀, C = c * n₀ := ⟨c⁻¹ * C, by field_simp⟩
  have cop := coprime_l_n h2 h3 ha hb hf (a := a) (b := b)
  have h₁ : l ^ 2 ∣ y * (n * (n - ι n₀) - 6 * x * l) := by
    refine dvd_of_dvd_smul hc ((cpow (cop.pow_left (m := 2)) 2).dvd_of_dvd_mul_left ?_)
    obtain ⟨r, hr⟩ := h
    exact ⟨r - 2 * ι c * l * y, by rw [nu_eq, map_mul] at hr; linear_combination hr⟩
  have h₂ : l ∣ y * (n - ι n₀) := by
    refine cop.dvd_of_dvd_mul_left ?_
    obtain ⟨r, hr⟩ := h₁
    exact ⟨l * r + 6 * x * y, by linear_combination hr⟩
  obtain ⟨Φ, hΦ⟩ : ∃ Φ, Φ = 27 * n₀ ^ 4 - 216 * b * n₀ ^ 2 + 16 * (4 * a ^ 3 + 27 * b ^ 2) := ⟨_, rfl⟩
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ, Ψ = 27 * (n ^ 3 + n ^ 2 * ι n₀ + n * ι n₀ ^ 2 + ι n₀ ^ 3) - 216 * ι b * (n + ι n₀) := ⟨_, rfl⟩
  have key : ι Φ + (n - ι n₀) * Ψ = 16 * l ^ 2 * (3 * x ^ 2 + 4 * ι a) := by
    simp only [hΦ, hΨ, fnL, map_add, map_sub, map_mul, map_pow, map_ofNat]
    linear_combination (27 * (n ^ 2 + 4 * (x ^ 3 + ι a * x + ι b)) - 216 * ι b) * fnN_sq (a := a) (b := b)
  obtain ⟨r, hr⟩ := h₁
  have h₃ : y * (n * ι Φ + 6 * x * l * Ψ) = l ^ 2 * (16 * y * n * (3 * x ^ 2 + 4 * ι a) - r * Ψ) := by
    linear_combination y * n * key - Ψ * hr
  by_cases h0 : Φ = 0
  swap
  · exact dvd_of_dvd_smul h0 (cop.dvd_of_dvd_mul_left
      ⟨l * (16 * y * n * (3 * x ^ 2 + 4 * ι a) - r * Ψ) - 6 * x * Ψ * y, by linear_combination h₃⟩)
  have l0 : l ≠ 0 := fun h0 => by have := pole_fnL h3 (a := a) (b := b); rw [h0, pole_zero] at this; omega
  have h₄ : l ∣ y * Ψ := by
    refine dvd_of_dvd_smul (mul_ne_zero h2 h3) ((coprime_l_x h2 h3 ha hb hf).dvd_of_dvd_mul_left
      ⟨16 * y * n * (3 * x ^ 2 + 4 * ι a) - r * Ψ, mul_left_cancel₀ l0 ?_⟩)
    rw [h0, map_zero] at h₃
    simp only [map_mul, map_ofNat]
    linear_combination h₃
  have hD := disc_ne h2 ha hf
  have ne : 108 * n₀ ^ 3 - 432 * b * n₀ ≠ 0 := fun e => by
    rcases mul_eq_zero.1 (cancel h2 h3 ha hb 2 3 0 0 (v := n₀ * (n₀ ^ 2 - 4 * b)) (by linear_combination e)) with z | z
    · exact hD (cancel h2 h3 ha hb 4 0 0 0 (by rw [z] at hΦ; linear_combination h0 - hΦ))
    · exact one_ne_zero (cancel h2 h3 ha hb 6 0 3 0 (v := 1) (by
        linear_combination h0 - hΦ - (27 * n₀ ^ 2 - 108 * b) * z))
  refine dvd_of_dvd_smul ne ?_
  obtain ⟨r₂, hr₂⟩ := h₂
  obtain ⟨r₄, hr₄⟩ := h₄
  exact ⟨r₄ - r₂ * (27 * (n ^ 2 + 2 * n * ι n₀ + 3 * ι n₀ ^ 2) - 216 * ι b), by
    simp only [map_sub, map_mul, map_pow, map_ofNat]
    rw [hΨ] at hr₄
    linear_combination hr₄ - (27 * (n ^ 2 + 2 * n * ι n₀ + 3 * ι n₀ ^ 2) - 216 * ι b) * hr₂⟩

section Same
variable {σ h : Fn a b} {δ : ℕ} (hσ : σ ≠ 0) (hp : pole σ + 4 ≤ δ) (t : Two δ h)
include hσ hp t

omit ha hb hf hσ in
theorem Two.indep (h0 : h ≠ 0) (hn : ¬n ∣ l ∧ ¬n ∣ x * l ∧ ¬n ∣ l * l) {α β : K} (e : ι α * (n * σ) + ι β * h = 0) :
    β = 0 := by
  by_contra hβ
  have d : n ∣ h := dvd_of_dvd_smul hβ ⟨-(ι α * σ), by linear_combination e⟩
  have lt : pole h < δ := by
    have := pole_mul_le (ι (-α)) (n * σ)
    have := pole_mul_le n σ
    rw [← pole_smul hβ, show ι β * h = ι (-α) * (n * σ) by rw [map_neg]; linear_combination e]
    rw [pole_algebraMap] at *
    rw [pole_fnN h2] at *
    omega
  have n0 := fnN_ne_zero (a := a) (b := b) h2
  have x0 : x ≠ 0 := fun h0 => by have := pole_fnX (a := a) (b := b); rw [h0, pole_zero] at this; omega
  have l0 : l ≠ 0 := fun h0 => by have := pole_fnL h3 (a := a) (b := b); rw [h0, pole_zero] at this; omega
  obtain ⟨c, ⟨e', rfl | rfl⟩ | ⟨e', rfl | rfl⟩ | ⟨e', rfl⟩ | ⟨e', rfl⟩⟩ := t <;>
    have hc : c ≠ 0 := fun z => h0 (by rw [z, map_zero, zero_mul])
  · exact hn.1 (dvd_of_dvd_smul hc d)
  · rw [pole_smul hc, pole_mul x0 n0, pole_fnX, pole_fnN h2] at lt; omega
  · exact hn.2.1 (dvd_of_dvd_smul hc d)
  · rw [pole_smul hc, pole_mul n0 n0, pole_fnN h2] at lt; omega
  · rw [pole_smul hc, pole_mul n0 l0, pole_fnN h2, pole_fnL h3] at lt; omega
  · exact hn.2.2 (dvd_of_dvd_smul hc d)

theorem Two.of_n (d : n ∣ σ) : 7 ≤ δ ∧ ∃ c : K, c ≠ 0 ∧ σ = ι c * n := by
  have := t.le
  obtain ⟨c, e⟩ := eq_smul_n h2 h3 ha hb hf d (by omega)
  have hc : c ≠ 0 := fun z => hσ (by rw [e, z, map_zero, zero_mul])
  rw [e, pole_smul hc, pole_fnN h2] at hp
  exact ⟨hp, c, hc, e⟩

theorem Two.of_l (d : l ∣ σ) : δ = 8 ∧ (∃ c : K, h = ι c * (l * l)) ∧ ∃ c : K, c ≠ 0 ∧ σ = ι c * l := by
  have := t.le
  obtain ⟨c, e⟩ := eq_smul_l h2 h3 ha hb hf d (by omega)
  have hc : c ≠ 0 := fun z => hσ (by rw [e, z, map_zero, zero_mul])
  rw [e, pole_smul hc, pole_fnL h3] at hp
  refine ⟨by omega, ?_, c, hc, e⟩
  obtain ⟨c', ⟨_, -⟩ | ⟨_, -⟩ | ⟨_, -⟩ | ⟨-, e'⟩⟩ := t
  exacts [by omega, by omega, by omega, ⟨c', e'⟩]

theorem Two.phi_two {c γ α β α' β' : K} (hc : c ≠ 0) :
    ι c * (φ * σ ^ 2) ≠ ι γ * ((ι α * (n * σ) + ι β * h) * (ι α' * (n * σ) + ι β' * h)) := fun e => by
  obtain ⟨σ', k, e₁, e₂⟩ := quadratic_form h2 h3 ha hb hf (h := h) hσ hc (A := γ * α * α') (B := γ * (α * β' + α' * β))
    (C := γ * β * β') (by rw [e]; simp only [map_add, map_mul]; ring)
  exact not_mon0 h2 h3 ha hb hf t.mon0 _ k (mul_ne_zero (ι_ne hc) fun z => hσ (by rw [e₁, z, mul_zero])) e₂

theorem Two.phi_one {c γ α β : K} (hc : c ≠ 0) {r : Fn a b} (t' : Two δ r) :
    ι c * (φ * σ ^ 2) ≠ ι γ * ((ι α * (n * σ) + ι β * h) * r) := fun e => by
  have l0 : l ≠ 0 := fun h0 => by have := pole_fnL h3 (a := a) (b := b); rw [h0, pole_zero] at this; omega
  have hl : l ∣ r → δ = 8 ∧ (∃ c : K, h = ι c * (l * l)) ∧ ∃ c : K, c ≠ 0 ∧ σ = ι c * l := fun d =>
    t.of_l h2 h3 ha hb hf hσ hp (l_dvd_of h2 h3 ha hb hf hc (coprime_l_phi h2 h3 ha hb hf)
      (e ▸ (d.mul_left _).mul_left _))
  have hn : n ∣ r → 7 ≤ δ := fun d => (t.of_n h2 h3 ha hb hf hσ hp (n_dvd_of h2 h3 ha hb hf hc
    (n_not_dvd_phi h2 h3 ha hb hf) (e ▸ (d.mul_left _).mul_left _))).1
  obtain ⟨k, ⟨d, rfl | rfl⟩ | ⟨d, rfl | rfl⟩ | ⟨d, rfl⟩ | ⟨d, rfl⟩⟩ := t'
  · have := (hl (dvd_mul_left _ _)).1; omega
  · have := hn ((dvd_mul_left _ _).mul_left _); omega
  · have := (hl ((dvd_mul_left _ _).mul_left _)).1; omega
  · have := hn ((dvd_mul_left _ _).mul_left _); omega
  · have := (hl ((dvd_mul_left _ _).mul_left _)).1; omega
  · obtain ⟨-, ⟨c₁, rfl⟩, c₂, hc₂, rfl⟩ := hl ((dvd_mul_left _ _).mul_left _)
    refine mul_ne_zero hc (pow_ne_zero 2 hc₂) (phi_notMem' h2 h3 ha hb (a := a) (b := b) ?_)
    rw [show ι (c * c₂ ^ 2) * φ = ι γ * ι k * (ι α * (n * (ι c₂ * l)) + ι β * (ι c₁ * (l * l))) from
      mul_left_cancel₀ (mul_ne_zero l0 l0) (by simp only [map_mul, map_pow]; linear_combination e)]
    exact mul_mem (mul_mem (ι_mem _) (ι_mem _)) (add_mem (mul_mem (ι_mem _) (mul_mem n_mem (mul_mem (ι_mem _) l_mem)))
      (mul_mem (ι_mem _) (mul_mem (ι_mem _) (mul_mem l_mem l_mem))))

theorem Two.nu_sq {c γ α β k : K} (hc : c ≠ 0) {r : Fn a b} (hr : δ = 6 ∧ r = ι k * n ∨ r = ι k * l) :
    ι c * (ν * σ ^ 3) ≠ ι γ * ((ι α * (n * σ) + ι β * h) * r) ^ 2 := fun e => by
  have l0 : l ≠ 0 := fun h0 => by have := pole_fnL h3 (a := a) (b := b); rw [h0, pole_zero] at this; omega
  rcases hr with ⟨d, rfl⟩ | rfl
  · have := (t.of_n h2 h3 ha hb hf hσ hp (n_dvd_of h2 h3 ha hb hf hc (n_not_dvd_nu h2 h3 ha hb hf)
      ⟨ι γ * (ι α * (n * σ) + ι β * h) ^ 2 * ι k ^ 2 * n, by rw [e]; ring⟩)).1
    omega
  obtain ⟨-, ⟨c₁, rfl⟩, c₂, hc₂, rfl⟩ := t.of_l h2 h3 ha hb hf hσ hp (l_dvd_of h2 h3 ha hb hf hc
    (coprime_l_nu h2 h3 ha hb hf) ⟨ι γ * (ι α * (n * σ) + ι β * h) ^ 2 * ι k ^ 2 * l, by rw [e]; ring⟩)
  refine not_isUnit_of_pole (t := l) (by rw [pole_fnL h3]; omega) ((coprime_l_nu h2 h3 ha hb hf).isUnit_of_dvd
    (dvd_of_dvd_smul (mul_ne_zero hc (pow_ne_zero 3 hc₂)) ⟨ι γ * (ι α * n * ι c₂ + ι β * ι c₁ * l) ^ 2 * ι k ^ 2,
      mul_left_cancel₀ (pow_ne_zero 3 l0) ?_⟩))
  simp only [map_mul, map_pow]
  linear_combination e

theorem Two.nu_three {c γ α₁ β₁ α₂ β₂ α₃ β₃ : K} (hc : c ≠ 0) : ι c * (ν * σ ^ 3) ≠
    ι γ * ((ι α₁ * (n * σ) + ι β₁ * h) * (ι α₂ * (n * σ) + ι β₂ * h) * (ι α₃ * (n * σ) + ι β₃ * h)) := fun e => by
  have l0 : l ≠ 0 := fun h0 => by have := pole_fnL h3 (a := a) (b := b); rw [h0, pole_zero] at this; omega
  have n0 := fnN_ne_zero (a := a) (b := b) h2
  have ev : ∀ α β : K, ι α * n + ι β * l ∈ Ev a b := fun α β =>
    add_mem (mul_mem (ι_mem _) n_mem) (mul_mem (ι_mem _) l_mem)
  have hn : n ∣ h → 7 ≤ δ ∧ ∃ c : K, c ≠ 0 ∧ σ = ι c * n := fun d => t.of_n h2 h3 ha hb hf hσ hp
    (n_dvd_of h2 h3 ha hb hf hc (n_not_dvd_nu h2 h3 ha hb hf)
      (e ▸ ((dvd_add ((dvd_mul_right _ _).mul_left _) (d.mul_left _)).mul_left _).mul_left _))
  have even : δ ≤ 6 → h ∈ (ofX a b).range → l ∣ h → False := fun d m dl => by
    obtain ⟨p, q, eσ, -⟩ := of_pole_le_two (t := σ) (by omega)
    have mι : ∀ c : K, ι c ∈ (ofX a b).range := fun c => ⟨C c, ofX_C c⟩
    have mσ : σ ∈ (ofX a b).range := eσ ▸ add_mem (mι p) (mul_mem (mι q) ⟨X, rfl⟩)
    have mf : f ∈ (ofX a b).range := ⟨4 * (X ^ 3 + C a * X + C b), by
      simp only [fnF, map_add, map_mul, map_pow, map_ofNat, ofX_C, ofX_X]⟩
    have z := even_eq_zero h2 (E := ι c * (ν * σ ^ 3) - h * (ι (γ * (α₁ * α₂ * β₃ + α₁ * β₂ * α₃ + β₁ * α₂ * α₃)) * f
        * σ ^ 2 + ι (γ * β₁ * β₂ * β₃) * h ^ 2))
      (O := -(ι (γ * α₁ * α₂ * α₃) * f * σ ^ 3 + ι (γ * (α₁ * β₂ * β₃ + β₁ * α₂ * β₃ + β₁ * β₂ * α₃)) * σ * h ^ 2))
      (sub_mem (mul_mem (mι _) (mul_mem ⟨_, rfl⟩ (pow_mem mσ 3))) (mul_mem m (add_mem
        (mul_mem (mul_mem (mι _) mf) (pow_mem mσ 2)) (mul_mem (mι _) (pow_mem m 2)))))
      (neg_mem (add_mem (mul_mem (mul_mem (mι _) mf) (pow_mem mσ 3)) (mul_mem (mul_mem (mι _) mσ) (pow_mem m 2))))
      (by rw [← fnN_sq']; simp only [map_add, map_mul]; linear_combination e)
    have := (t.of_l h2 h3 ha hb hf hσ hp (l_dvd_of h2 h3 ha hb hf hc (coprime_l_nu h2 h3 ha hb hf)
      (sub_eq_zero.1 z ▸ dl.mul_right _))).1
    omega
  have ml : l ∈ (ofX a b).range := ⟨3 * X ^ 2 + C a, by
    simp only [fnL, map_add, map_mul, map_pow, map_ofNat, ofX_C, ofX_X]⟩
  obtain ⟨k, ⟨d, e' | e'⟩ | ⟨d, e' | e'⟩ | ⟨d, e'⟩ | ⟨d, e'⟩⟩ := id t
  · exact even (by omega) (e' ▸ mul_mem ⟨C k, ofX_C k⟩ ml) (e' ▸ dvd_mul_left _ _)
  · have := (hn (e' ▸ (dvd_mul_left _ _).mul_left _)).1; omega
  · exact even (by omega) (e' ▸ mul_mem ⟨C k, ofX_C k⟩ (mul_mem ⟨X, rfl⟩ ml)) (e' ▸ (dvd_mul_left _ _).mul_left _)
  · have := (hn (e' ▸ (dvd_mul_left _ _).mul_left _)).1; omega
  · obtain ⟨-, c₂, hc₂, e₂⟩ := hn (e' ▸ (dvd_mul_right _ _).mul_left _)
    refine mul_ne_zero hc (pow_ne_zero 3 hc₂) (nu_notMem h2 h3 ha hb (a := a) (b := b) ?_)
    rw [show ι (c * c₂ ^ 3) * ν = ι γ * ((ι (α₁ * c₂) * n + ι (β₁ * k) * l) * (ι (α₂ * c₂) * n + ι (β₂ * k) * l)
      * (ι (α₃ * c₂) * n + ι (β₃ * k) * l)) from mul_left_cancel₀ (pow_ne_zero 3 n0) (by
        rw [e', e₂] at e; simp only [map_mul, map_pow]; linear_combination e)]
    exact mul_mem (ι_mem _) (mul_mem (mul_mem (ev _ _) (ev _ _)) (ev _ _))
  · obtain ⟨-, -, c₂, hc₂, e₂⟩ := t.of_l h2 h3 ha hb hf hσ hp (l_dvd_of_dvd_pow h2 h3 ha hb hf (k := 3)
      (l_dvd_of_sq h2 h3 ha hb hf hc (C := γ * α₁ * α₂ * α₃) ⟨ι γ * ι k * (ι β₁ * (ι α₂ * (n * σ) + ι β₂ * h)
        * (ι α₃ * (n * σ) + ι β₃ * h) + ι α₁ * (n * σ) * (ι β₂ * (ι α₃ * (n * σ) + ι β₃ * h) + ι α₂ * (n * σ) * ι β₃)), by
          rw [e'] at e ⊢; simp only [map_mul]; linear_combination e⟩))
    refine mul_ne_zero hc (pow_ne_zero 3 hc₂) (nu_notMem h2 h3 ha hb (a := a) (b := b) ?_)
    rw [show ι (c * c₂ ^ 3) * ν = ι γ * ((ι (α₁ * c₂) * n + ι (β₁ * k) * l) * (ι (α₂ * c₂) * n + ι (β₂ * k) * l)
      * (ι (α₃ * c₂) * n + ι (β₃ * k) * l)) from mul_left_cancel₀ (pow_ne_zero 3 l0) (by
        rw [e', e₂] at e; simp only [map_mul, map_pow]; linear_combination e)]
    exact mul_mem (ι_mem _) (mul_mem (mul_mem (ev _ _) (ev _ _)) (ev _ _))

end Same

theorem n_not_dvd_l : ¬n ∣ l ∧ ¬n ∣ x * l ∧ ¬n ∣ l * l := by
  have p := prime_n h2 h3 ha hb hf (a := a) (b := b)
  have hl : ¬n ∣ l := fun d => p.not_unit ((coprime_l_n h2 h3 ha hb hf).symm.isUnit_of_dvd d)
  have hx : ¬n ∣ x := fun d => by
    have := pole_fnX (a := a) (b := b)
    rw [of_n_dvd h2 d (by omega), pole_zero] at this
    omega
  exact ⟨hl, fun d => (p.dvd_or_dvd d).elim hx hl, fun d => (p.dvd_or_dvd d).elim hl hl⟩

variable {s : (Fn a b)[X]} (hδ : 5 ≤ s.natDegree) (hp : pole s.leadingCoeff + 4 ≤ s.natDegree)
  (hm : InCone (C (fnN a b) * s))
include hδ

theorem not_high_of_mon {F : Pl} (h : Mon s.leadingCoeff s.natDegree F.natDegree F.leadingCoeff) : ¬HighS s F := by
  have hσ : s.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 (by rintro rfl; simp at hδ)
  rintro (⟨d, c, hc, e⟩ | ⟨d, c, hc, e⟩ | ⟨d, c, hc, e⟩) <;> rw [d, e] at h
  · exact hc (not_mon_phi h2 h3 ha hb hf hσ (δ := s.natDegree) (by omega) (k := 0) (by simpa using h))
  · exact hc (not_mon_nu h2 h3 ha hb hf hσ (by omega) h)
  · exact hc (not_mon_lam h2 h3 ha hb hf hσ (by omega) h)

omit h3 ha hb hf in
theorem gift_kinds {y : Pl} (hy : y ∈ Gift s) : y ∈ Low0 a b ∨
    y.natDegree = s.natDegree ∧ ∃ α : K, y.leadingCoeff = ι α * (n * s.leadingCoeff) := by
  obtain ⟨c, r, hr, rfl⟩ := (@mem_step K _ Pl _ _ _ _ _).1 hy
  by_cases hc : c = 0
  · rw [hc, zero_smul, zero_add]; exact .inl hr
  · obtain ⟨d, e⟩ := top_smul hc (C n * s)
    rw [natDegree_C_mul (fnN_ne_zero h2)] at d
    obtain ⟨d', e'⟩ := top_add (u := c • (C n * s)) (v := r) (by have := hr.1; omega)
    exact .inr ⟨d'.trans d, c, by rw [e', e, leadingCoeff_mul, leadingCoeff_C]⟩

omit h3 ha hb hf in
theorem gift_coeff {y : Pl} (hy : y ∈ Gift s) : y.natDegree ≤ s.natDegree ∧
    ∃ α : K, y.coeff s.natDegree = ι α * (n * s.leadingCoeff) := by
  rcases gift_kinds h2 hδ hy with m | ⟨d, α, e⟩
  · have := m.1
    exact ⟨by omega, 0, by rw [coeff_eq_zero_of_natDegree_lt (by omega), map_zero, zero_mul]⟩
  · exact ⟨d.le, α, by rw [← e, lc_eq d]⟩

omit h3 ha hb hf in
theorem gift_mon {y : Pl} (hy : y ∈ Gift s) : Mon s.leadingCoeff s.natDegree y.natDegree y.leadingCoeff := by
  rcases gift_kinds h2 hδ hy with m | ⟨d, α, e⟩
  · exact low0_mon _ _ m
  · exact ⟨α, 0, 1, 0, 1, by omega, by rw [e]; ring⟩

omit h2 h3 ha hb hf hδ in
/-- The members of a step whose product has a higher weight than all older values. -/
theorem step_kinds {V : Submodule K Pl} {q y : Pl} (hV : ∀ y ∈ V, y.natDegree < q.natDegree)
    (hy : y ∈ V ⊔ Submodule.span K {q}) :
    y ∈ V ∨ y.natDegree = q.natDegree ∧ ∃ γ : K, y.leadingCoeff = ι γ * q.leadingCoeff := by
  obtain ⟨c, r, hr, rfl⟩ := (@mem_step K _ Pl _ _ _ _ _).1 hy
  by_cases hc : c = 0
  · rw [hc, zero_smul, zero_add]; exact .inl hr
  · obtain ⟨d, e⟩ := top_smul hc q
    obtain ⟨d', e'⟩ := top_add (u := c • q) (v := r) (by have := hV r hr; omega)
    exact .inr ⟨d'.trans d, c, e'.trans e⟩

include hp hm

theorem not_high_deep {u₁ v₁ u₂ v₂ u v w : Pl} (hu₁ : u₁ ∈ Gift s) (hv₁ : v₁ ∈ Gift s)
    (d₁ : 5 ≤ (u₁ * v₁).natDegree) (n₁ : u₁ * v₁ ∉ Gift s) (hu₂ : u₂ ∈ Gift s ⊔ Submodule.span K {u₁ * v₁})
    (hv₂ : v₂ ∈ Gift s ⊔ Submodule.span K {u₁ * v₁}) (n₂ : u₂ ∉ Gift s) (g₂ : 1 ≤ v₂.natDegree)
    (hu : u ∈ Gift s ⊔ Submodule.span K {u₁ * v₁} ⊔ Submodule.span K {u₂ * v₂})
    (hv : v ∈ Gift s ⊔ Submodule.span K {u₁ * v₁} ⊔ Submodule.span K {u₂ * v₂})
    (hw : w ∈ Gift s ⊔ Submodule.span K {u₁ * v₁} ⊔ Submodule.span K {u₂ * v₂})
    (hn : u ∉ Gift s ⊔ Submodule.span K {u₁ * v₁}) (huv : Proper u v) : ¬HighS s (u * v + w) := by
  have hσ : s.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 (by rintro rfl; simp at hδ)
  have p0 : u₁ * v₁ ≠ 0 := fun h0 => n₁ (h0 ▸ zero_mem _)
  have dp := natDegree_mul (left_ne_zero_of_mul p0) (right_ne_zero_of_mul p0)
  have dq := natDegree_mul (p := u₂) (q := v₂) (fun h0 => n₂ (h0 ▸ zero_mem _)) fun h0 => by simp [h0] at g₂
  have lq := leadingCoeff_mul u₂ v₂
  -- the top of the third value, once the second product has the highest weight
  have third : (∀ y ∈ Gift s ⊔ Submodule.span K {u₁ * v₁}, y.natDegree < (u₂ * v₂).natDegree) →
      (u.natDegree = (u₂ * v₂).natDegree ∧ ∃ γ : K, u.leadingCoeff = ι γ * (u₂ * v₂).leadingCoeff) ∧
      (u * v + w = w ∨ 1 ≤ v.natDegree ∧ (u * v + w).natDegree = u.natDegree + v.natDegree ∧
        (u * v + w).leadingCoeff = u.leadingCoeff * v.leadingCoeff) := fun lt => by
    have ku := (step_kinds lt hu).resolve_left hn
    refine ⟨ku, huv.imp (fun h0 => by rw [h0, zero_add]) fun h => ?_⟩
    have dw : w.natDegree ≤ (u₂ * v₂).natDegree := (step_kinds lt hw).elim (fun m => (lt w m).le) fun k => k.1.le
    obtain ⟨d, e⟩ := top_add (u := u * v) (v := w) (by omega)
    exact ⟨h.2.1, by omega, by rw [e, leadingCoeff_mul]⟩
  by_cases same : (u₁ * v₁).natDegree = s.natDegree
  swap
  · -- all top forms are monomials
    have mp : Mon s.leadingCoeff s.natDegree (u₁ * v₁).natDegree (u₁ * v₁).leadingCoeff := by
      rw [dp, leadingCoeff_mul]; exact (gift_mon h2 hδ hu₁).mul (gift_mon h2 hδ hv₁)
    have k₁ : ∀ y ∈ Gift s ⊔ Submodule.span K {u₁ * v₁}, Mon s.leadingCoeff s.natDegree y.natDegree y.leadingCoeff ∧
        (y.natDegree ≤ (u₁ * v₁).natDegree ∨ y.natDegree ≤ s.natDegree) ∧
        (y ∉ Gift s → (u₁ * v₁).natDegree ≤ y.natDegree) := fun y hy => by
      obtain ⟨c, r, hr, rfl⟩ := (@mem_step K _ Pl _ _ _ _ _).1 hy
      have dr := (gift_coeff h2 hδ hr).1
      by_cases hc : c = 0
      · rw [hc, zero_smul, zero_add]; exact ⟨gift_mon h2 hδ hr, .inr dr, fun h => absurd hr h⟩
      obtain ⟨d, e⟩ := top_smul hc (u₁ * v₁)
      rcases Nat.lt_or_ge r.natDegree (u₁ * v₁).natDegree with lt | ge
      · obtain ⟨d', e'⟩ := top_add (u := c • (u₁ * v₁)) (v := r) (by omega)
        rw [d', e', d, e]
        exact ⟨mp.smul c, .inl le_rfl, fun _ => le_rfl⟩
      · have : r.natDegree = s.natDegree := by
          rcases gift_kinds h2 hδ hr with m | m
          · have := m.1; omega
          · exact m.1
        obtain ⟨d', e'⟩ := top_add (u := r) (v := c • (u₁ * v₁)) (by omega)
        rw [add_comm, d', e']
        exact ⟨gift_mon h2 hδ hr, .inr dr, fun _ => ge⟩
    have big := (k₁ u₂ hu₂).2.2 n₂
    have mq : Mon s.leadingCoeff s.natDegree (u₂ * v₂).natDegree (u₂ * v₂).leadingCoeff := by
      rw [dq, lq]; exact (k₁ u₂ hu₂).1.mul (k₁ v₂ hv₂).1
    rcases Nat.lt_or_ge s.natDegree (u₂ * v₂).natDegree with lt | ge
    · have lt' : ∀ y ∈ Gift s ⊔ Submodule.span K {u₁ * v₁}, y.natDegree < (u₂ * v₂).natDegree := fun y hy => by
        have := (k₁ y hy).2.1; omega
      have k₂ : ∀ y ∈ Gift s ⊔ Submodule.span K {u₁ * v₁} ⊔ Submodule.span K {u₂ * v₂},
          Mon s.leadingCoeff s.natDegree y.natDegree y.leadingCoeff := fun y hy => by
        rcases step_kinds lt' hy with m | ⟨d, γ, e⟩
        · exact (k₁ y m).1
        · rw [d, e]; exact mq.smul γ
      refine not_high_of_mon h2 h3 ha hb hf hδ ?_
      rcases (third lt').2 with e | ⟨-, d, e⟩
      · rw [e]; exact k₂ w hw
      · rw [d, e]; exact (k₂ u hu).mul (k₂ v hv)
    · have one : (1 : Pl) ∈ Gift s ⊔ Submodule.span K {u₁ * v₁} ⊔ Submodule.span K {u₂ * v₂} :=
        Submodule.mem_sup_left (Submodule.mem_sup_left (one_mem_Gift s))
      refine not_high_of_le h2 h3 ha hb hf hδ hp hm (h := (u₂ * v₂).coeff s.natDegree) (fun y hy => ?_)
        (fun σ' c k hσ' => not_mon0 h2 h3 ha hb hf ?_ c k hσ')
        (add_mem (Submodule.mul_mem_mul hu hv) (by simpa using Submodule.mul_mem_mul hw one))
      · obtain ⟨γ, y₁, hy₁, rfl⟩ := (@mem_step K _ Pl _ _ _ _ _).1 hy
        obtain ⟨β, y₀, hy₀, rfl⟩ := (@mem_step K _ Pl _ _ _ _ _).1 hy₁
        obtain ⟨d₀, α, e₀⟩ := gift_coeff h2 hδ hy₀
        have := natDegree_smul_le γ (u₂ * v₂)
        have := natDegree_smul_le β (u₁ * v₁)
        have := natDegree_add_le (β • (u₁ * v₁)) y₀
        have := natDegree_add_le (γ • (u₂ * v₂)) (β • (u₁ * v₁) + y₀)
        exact ⟨by omega, α, γ, by
          rw [coeff_add, coeff_add, coeff_smul', e₀, coeff_eq_zero_of_natDegree_lt (p := β • (u₁ * v₁)) (by omega)]
          ring⟩
      · rcases ge.eq_or_lt with d | d
        · rw [← lc_eq d, lq]
          exact ((k₁ u₂ hu₂).1.mon0 (by omega)).mul ((k₁ v₂ hv₂).1.mon0 (by omega))
        · rw [coeff_eq_zero_of_natDegree_lt d]; exact ⟨0, 0, 0, 0, by simp⟩
  -- the first product has the weight of `Z'`
  have cone : ∀ y ∈ Gift s, InCone y := fun y hy => by
    obtain ⟨c, r, hr, rfl⟩ := (@mem_step K _ Pl _ _ _ _ _).1 hy
    exact (InCone.smul' hm c).add (Low.cone h2 h3 (Low0.low hr))
  have lu : u₁ ∈ Low0 a b := (gift_kinds h2 hδ hu₁).resolve_right fun k =>
    n₁ (mul_comm v₁ u₁ ▸ mul_mem_of_const (cone _ hv₁) (by omega) hu₁)
  have lv : v₁ ∈ Low0 a b := (gift_kinds h2 hδ hv₁).resolve_right fun k =>
    n₁ (mul_mem_of_const (cone _ hu₁) (by omega) hv₁)
  have t := two_of_low lu lv (by omega)
  rw [← dp, same, ← leadingCoeff_mul] at t
  have d8 := t.le
  have k₁ : ∀ y ∈ Gift s ⊔ Submodule.span K {u₁ * v₁}, y ∈ Low0 a b ∨ y.natDegree = s.natDegree ∧
      ∃ α β : K, y.leadingCoeff = ι α * (n * s.leadingCoeff) + ι β * (u₁ * v₁).leadingCoeff := fun y hy => by
    obtain ⟨c, r, hr, rfl⟩ := (@mem_step K _ Pl _ _ _ _ _).1 hy
    by_cases hc : c = 0
    · rw [hc, zero_smul, zero_add]
      exact (gift_kinds h2 hδ hr).imp_right fun ⟨d, α, e⟩ => ⟨d, α, 0, by rw [e, map_zero, zero_mul, add_zero]⟩
    obtain ⟨dr, α, er⟩ := gift_coeff h2 hδ hr
    have e : (c • (u₁ * v₁) + r).coeff s.natDegree = ι α * (n * s.leadingCoeff) + ι c * (u₁ * v₁).leadingCoeff := by
      rw [coeff_add, coeff_smul', er, ← lc_eq same, add_comm]
    have := natDegree_smul_le c (u₁ * v₁)
    have := natDegree_add_le (c • (u₁ * v₁)) r
    have d : (c • (u₁ * v₁) + r).natDegree = s.natDegree := le_antisymm (by omega) (le_natDegree_of_ne_zero fun h0 =>
      hc (t.indep h2 h3 hp (leadingCoeff_ne_zero.2 p0) (n_not_dvd_l h2 h3 ha hb hf) (e.symm.trans h0)))
    exact .inr ⟨d, α, c, by rw [lc_eq d, e]⟩
  obtain ⟨du₂, α, β, eu₂⟩ := (k₁ u₂ hu₂).resolve_left fun m => n₂ (Submodule.mem_sup_left m)
  have lt : ∀ y ∈ Gift s ⊔ Submodule.span K {u₁ * v₁}, y.natDegree < (u₂ * v₂).natDegree := fun y hy => by
    rcases k₁ y hy with m | m
    · have := m.1; omega
    · omega
  obtain ⟨⟨du, γ, eu⟩, top⟩ := third lt
  intro hi
  rcases top with e | ⟨v₁', d, e⟩
  · rw [e] at hi
    obtain ⟨dw, γ', ew⟩ := (step_kinds lt hw).resolve_left fun m => by
      rcases k₁ w m with m | m
      · have := m.1; rcases hi with h | h | h <;> omega
      · rcases hi with h | h | h <;> omega
    rcases k₁ v₂ hv₂ with m | ⟨dv₂, α', β', ev₂⟩
    · have := m.1; rcases hi with h | h | h <;> omega
    · rcases hi with ⟨-, c, hc, e'⟩ | h | h
      · exact t.phi_two h2 h3 ha hb hf hσ hp hc (by rw [← e', ew, lq, eu₂, ev₂])
      · omega
      · omega
  rw [eu, lq, eu₂] at e
  rcases k₁ v₂ hv₂ with m₂ | ⟨dv₂, α', β', ev₂⟩
  · have := m₂.1
    rcases step_kinds lt hv with m | ⟨dv, γ', ev⟩
    · rcases k₁ v m with m | m
      · have := m.1
        obtain ⟨d', c, hc, e'⟩ := hi.resolve_right (by rintro (h | h) <;> omega)
        have t' := two_of_low m₂ m (by omega)
        rw [show v₂.natDegree + v.natDegree = s.natDegree by omega] at t'
        exact t.phi_one h2 h3 ha hb hf hσ hp hc t' (γ := γ) (α := α) (β := β) (by rw [← e', e]; ring)
      · rcases hi with h | h | h <;> omega
    · obtain ⟨d', c, hc, e'⟩ := (hi.resolve_left fun h => by omega).resolve_right fun h => by omega
      obtain ⟨-, -, -, -, j3, j4, _, -, -, -, v3, v4⟩ := m₂
      rw [mul_zero, add_zero] at v4
      rw [ev, lq, eu₂] at e
      rcases (by omega : v₂.natDegree = 3 ∧ s.natDegree = 6 ∨ v₂.natDegree = 4) with ⟨j, d6⟩ | j
      · exact t.nu_sq h2 h3 ha hb hf hσ hp hc (.inl ⟨d6, (lc_eq j).trans v3⟩) (γ := γ * γ') (α := α) (β := β)
          (by rw [← e', e, map_mul]; ring)
      · exact t.nu_sq h2 h3 ha hb hf hσ hp hc (.inr ((lc_eq j).trans v4)) (γ := γ * γ') (α := α) (β := β)
          (by rw [← e', e, map_mul]; ring)
  · rw [ev₂] at e
    rcases step_kinds lt hv with m | ⟨dv, γ', ev⟩
    · rcases k₁ v m with m | ⟨dv, α'', β'', ev⟩
      · have := m.1; rcases hi with h | h | h <;> omega
      · obtain ⟨d', c, hc, e'⟩ := (hi.resolve_left fun h => by omega).resolve_right fun h => by omega
        exact t.nu_three h2 h3 ha hb hf hσ hp hc (γ := γ) (α₁ := α) (β₁ := β) (α₂ := α') (β₂ := β') (α₃ := α'')
          (β₃ := β'') (by rw [← e', e, ev]; ring)
    · obtain ⟨d', c, hc, e'⟩ := (hi.resolve_left fun h => by omega).resolve_left fun h => by omega
      exact hc (lam_ne_sq' h2 h3 ha hb hf (pow_ne_zero 2 hσ) (c := γ * γ') (w := (u₂ * v₂).leadingCoeff) (by
        rw [ev, lq, eu₂, ev₂] at e
        rw [lq, eu₂, ev₂, map_mul]
        linear_combination e - e'))

end NistP.LowerBound.OnCurve
