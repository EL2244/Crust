import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.Algebra.Order.Round
import Mathlib.Data.Real.Archimedean
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic
/-! Deterministic steps of a pass: solving from power sums (Lemma 1(a)), the verdict (Theorem 1(a)), and the exponent of a Gaussian conditioned on h (Theorem 1(b)). -/
open Matrix Finset
namespace CheckedPass

/-- In a ring where 2 is nilpotent and R/(2) is a field, an element that is nonzero mod 2 is a unit. So `syndrome` below also serves a plaintext modulus that is a power of two. -/
theorem unit_of_res {R F : Type*} [CommRing R] [Field F] (φ : R →+* F) (hs : Function.Surjective φ)
    (h2 : IsNilpotent (2 : R)) (hk : ∀ x, φ x = 0 → (2 : R) ∣ x) (x : R) (hx : φ x ≠ 0) : IsUnit x := by
  obtain ⟨y, hy⟩ := hs (φ x)⁻¹
  obtain ⟨z, hz⟩ := hk (x * y - 1) (by simp [hy, hx])
  have hn : IsNilpotent (2 * z) := (Commute.all _ _).isNilpotent_mul_right h2
  have : IsUnit (x * y) := by
    have e : x * y = 1 + 2 * z := by rw [← hz]; ring
    rw [e]; exact hn.isUnit_one_add
  exact isUnit_of_mul_isUnit_left this

/-- The first u power sums fix any u records with distinct residues. -/
theorem syndrome {R F : Type*} [CommRing R] [Field F] (φ : R →+* F) (hu : ∀ x, φ x ≠ 0 → IsUnit x)
    {u : ℕ} (ξ : Fin u → R) (hξ : Function.Injective (φ ∘ ξ)) (X X' : Fin u → R)
    (h : ∀ k : Fin u, ∑ i, ξ i ^ (k : ℕ) * X i = ∑ i, ξ i ^ (k : ℕ) * X' i) : X = X' := by
  have hd : IsUnit (vandermonde ξ).det := by
    apply hu
    rw [RingHom.map_det]
    have : φ.mapMatrix (vandermonde ξ) = vandermonde (φ ∘ ξ) := by ext i j; simp [vandermonde]
    rw [this]; exact det_vandermonde_ne_zero_iff.mpr hξ
  have hm : IsUnit (vandermonde ξ) := (isUnit_iff_isUnit_det _).mpr hd
  apply vecMul_injective_of_isUnit hm
  ext k
  simpa [vecMul, dotProduct, vandermonde, mul_comm] using h k

def Near (q Th x : ℝ) : Prop := ∃ k : ℤ, |x - q * k| < Th

/-- Rounding step: q = p D + 1, |Y| ≤ g p / 2, residual under D/2 - g. -/
theorem round_ok (p D : ℕ) (g : ℝ) (hp : 0 < p) (Y : ℤ) (ρ : ℝ) (hY : |(Y : ℝ)| ≤ g * p / 2)
    (hρ : Near (p * D + 1) (D / 2 - g) ρ) :
    ((round ((p : ℝ) / (p * D + 1) * (D * Y + ρ)) : ℤ) : ZMod p) = (Y : ZMod p) := by
  obtain ⟨k, hk⟩ := hρ
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hq : (0 : ℝ) < p * D + 1 := by positivity
  set r := ρ - (p * D + 1) * k with hr
  have e : (p : ℝ) / (p * D + 1) * (D * Y + ρ) = (p * r - Y) / (p * D + 1) + ((Y + p * k : ℤ) : ℝ) := by
    push_cast; field_simp; rw [hr]; ring
  have hg : 0 ≤ g * p / 2 := le_trans (abs_nonneg _) hY
  have b : |(p * r - Y) / (p * D + 1)| < 1 / 2 := by
    rw [abs_div, abs_of_pos hq, div_lt_iff₀ hq]
    have : |p * r - Y| ≤ p * |r| + |(Y : ℝ)| := by
      have := abs_sub (p * r) (Y : ℝ); rwa [abs_mul, abs_of_pos hp'] at this
    nlinarith [mul_lt_mul_of_pos_left hk hp']
  have z : round ((p * r - Y) / (p * D + 1) : ℝ) = 0 := by
    rw [round_eq_zero_iff]; constructor <;> linarith [abs_lt.mp b]
  rw [e, round_add_intCast, z]; simp

/-- The verdict is the test on h + delta, for any reply, unless a false record passes Chk. -/
theorem verdict {C Rec : Type*} (p D : ℕ) (g : ℝ) (hp : 0 < p) (enc : Rec → C → ℤ) (solve : (C → ZMod p) → Rec)
    (Chk : Rec → Prop) (X : Rec) (hs : solve (fun c => enc X c) = X) (hc : Chk X)
    (hY : ∀ c, |(enc X c : ℝ)| ≤ g * p / 2) (ρ : C → ℝ) :
    let v := fun c => (D : ℝ) * enc X c + ρ c
    let X' := solve fun c => (round ((p : ℝ) / (p * D + 1) * v c) : ℤ)
    let acc := Chk X' ∧ ∀ c, Near (p * D + 1) (D / 2 - g) (v c - D * enc X' c)
    (Chk X' ∧ X' ≠ X) ∨ ((acc ↔ ∀ c, Near (p * D + 1) (D / 2 - g) (ρ c)) ∧ (acc → X' = X)) := by
  intro v X' acc
  by_cases h : Chk X' ∧ X' ≠ X
  · exact .inl h
  have eq : Chk X' → X' = X := fun c => by_contra fun n => h ⟨c, n⟩
  refine .inr ⟨⟨fun a c => ?_, fun n => ?_⟩, fun a => eq a.1⟩
  · have := a.2 c; rw [eq a.1] at this; simpa [v] using this
  · have e : X' = X := by
      have : (fun c => ((round ((p : ℝ) / (p * D + 1) * v c) : ℤ) : ZMod p)) = fun c => (enc X c : ZMod p) :=
        funext fun c => round_ok p D g hp _ _ (hY c) (n c)
      simp only [X', this, hs]
    exact ⟨e ▸ hc, fun c => by rw [e]; simpa [v] using n c⟩

/-- Given h, the exponent of e is a quadratic form centred at c with matrix P = I/a + M^T M/b. -/
theorem exponent {R C : Type*} [Fintype R] [Fintype C] [DecidableEq C] (M : Matrix R C ℝ) (a b : ℝ) (h : R → ℝ) (c e : C → ℝ)
    (hc : ((a⁻¹ • (1 : Matrix C C ℝ)) + b⁻¹ • (Mᵀ * M)) *ᵥ c = b⁻¹ • (Mᵀ *ᵥ h)) :
    let P := (a⁻¹ • (1 : Matrix C C ℝ)) + b⁻¹ • (Mᵀ * M)
    a⁻¹ * (e ⬝ᵥ e) + b⁻¹ * ((h - M *ᵥ e) ⬝ᵥ (h - M *ᵥ e)) = (e - c) ⬝ᵥ P *ᵥ (e - c) + (b⁻¹ * (h ⬝ᵥ h) - c ⬝ᵥ P *ᵥ c) := by
  intro P
  have t (x : C → ℝ) (y : R → ℝ) : x ⬝ᵥ Mᵀ *ᵥ y = (M *ᵥ x) ⬝ᵥ y := by rw [dotProduct_mulVec, vecMul_transpose]
  have q (x y : C → ℝ) : x ⬝ᵥ P *ᵥ y = a⁻¹ * (x ⬝ᵥ y) + b⁻¹ * ((M *ᵥ x) ⬝ᵥ (M *ᵥ y)) := by
    simp only [P, add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul, ← mulVec_mulVec, t]
  have k : e ⬝ᵥ P *ᵥ c = b⁻¹ * ((M *ᵥ e) ⬝ᵥ h) := by simp only [P, hc, dotProduct_smul, smul_eq_mul, t]
  have s : c ⬝ᵥ P *ᵥ e = e ⬝ᵥ P *ᵥ c := by rw [q, q, dotProduct_comm c e, dotProduct_comm (M *ᵥ c)]
  rw [mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, s, k, q e e,
    dotProduct_comm h (M *ᵥ e)]
  ring

/-- and P is at most 1/(2 s0^2) under the width condition. -/
theorem precision {R C : Type*} [Fintype R] [Fintype C] (M : Matrix R C ℝ) (a b β s : ℝ) (hb : 0 < b)
    (hM : ∀ x, (M *ᵥ x) ⬝ᵥ (M *ᵥ x) ≤ β ^ 2 * (x ⬝ᵥ x)) (hs : 2 * (a⁻¹ + β ^ 2 / b) ≤ s⁻¹) (x : C → ℝ) :
    a⁻¹ * (x ⬝ᵥ x) + b⁻¹ * ((M *ᵥ x) ⬝ᵥ (M *ᵥ x)) ≤ (2 * s)⁻¹ * (x ⬝ᵥ x) := by
  have hx : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have h1 := mul_le_mul_of_nonneg_left (hM x) (inv_nonneg.mpr hb.le)
  have h2 := mul_le_mul_of_nonneg_right hs hx
  rw [mul_inv]; rw [div_eq_mul_inv] at h2; nlinarith
end CheckedPass
