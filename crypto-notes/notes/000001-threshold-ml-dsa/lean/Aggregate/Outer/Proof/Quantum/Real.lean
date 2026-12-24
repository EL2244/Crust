import Aggregate.Outer.Proof.Quantum.Defs

open Classical Finset
open scoped ComplexConjugate

namespace Aggregate.Iop.Oracle.Flow

theorem sqrt_add_sqrt_mul (x y m : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hm : 0 ≤ m) :
    √x + √(m * y) ≤ √((m + 1) * (x + y)) := by
  refine Real.le_sqrt_of_sq_le ?_
  rw [Real.sqrt_mul hm]
  nlinarith [Real.sq_sqrt hx, Real.sq_sqrt hy, Real.sq_sqrt hm, sq_nonneg (√m * √x - √y)]

theorem sqrt_calls (ξ k k' : ℝ) (m : ℕ) (hξ : 0 ≤ ξ) (hk' : 0 ≤ k') (h : k' + ξ ≤ k) :
    √ξ + √(m * k') ≤ √((m + 1 : ℕ) * k) := by
  refine (sqrt_add_sqrt_mul ξ k' m hξ hk' (by positivity)).trans (Real.sqrt_le_sqrt ?_)
  push_cast
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

theorem ampLeft_step (g lam r : ℝ) (hlam : 0 ≤ lam) (q n ql dl k : ℕ) (h1 : ql ≤ q)
    (h2 : k ≤ ql) (h3 : 1 ≤ dl) :
    √(g ^ 2 + lam * (n + (q - ql) + k : ℕ)) * √(2 * k) + Real.pi * r * k +
      ampLeft g lam r q n (ql - k) (dl - 1) ≤ ampLeft g lam r q n ql dl := by
  obtain ⟨U, rfl⟩ := Nat.exists_eq_add_of_le' h1
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h2
  simp only [ampLeft, Nat.add_sub_cancel]
  set G := g ^ 2 + lam * n with hG
  have hG0 : 0 ≤ G := by positivity
  set x : ℝ := 2 * k * G + lam * (2 * k * U + k ^ 2) with hx
  set y : ℝ := 2 * m * G + lam * (2 * m * (U + k) + m ^ 2) with hy
  have hx0 : 0 ≤ x := by positivity
  have hy0 : 0 ≤ y := by positivity
  have e1 : 2 * (m : ℝ) * G + lam * (((U + (m + k) : ℕ) : ℝ) ^ 2 - ((U + (m + k) : ℕ) - m) ^ 2) =
      y := by rw [hy]; push_cast; ring
  have e2 : 2 * ((m + k : ℕ) : ℝ) * G +
      lam * (((U + (m + k) : ℕ) : ℝ) ^ 2 - ((U + (m + k) : ℕ) - (m + k : ℕ)) ^ 2) = x + y := by
    rw [hx, hy]; push_cast; ring
  have e3 : √(g ^ 2 + lam * (n + U + k : ℕ)) * √(2 * k) ≤ √x + √lam * k := by
    rw [← Real.sqrt_mul (by positivity)]
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have : (g ^ 2 + lam * (n + U + k : ℕ)) * (2 * k) = x + lam * k ^ 2 := by
      rw [hx, hG]; push_cast; ring
    rw [this]
    have : 0 ≤ √x * (√lam * k) := by positivity
    nlinarith [Real.sq_sqrt hx0, Real.sq_sqrt hlam]
  have e4 : √x + √((min (dl - 1) m : ℕ) * y) ≤ √((min dl (m + k) : ℕ) * (x + y)) := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · have : x = 0 := by simp [hx]
      rw [this, Real.sqrt_zero, zero_add, zero_add]
      gcongr <;> omega
    · refine (sqrt_add_sqrt_mul x y _ hx0 hy0 (by positivity)).trans (Real.sqrt_le_sqrt ?_)
      have : ((min (dl - 1) m : ℕ) : ℝ) + 1 ≤ (min dl (m + k) : ℕ) := by
        exact_mod_cast (by omega : min (dl - 1) m + 1 ≤ min dl (m + k))
      gcongr
  rw [e1, e2]
  push_cast at e3 e4 ⊢
  nlinarith

theorem best_x (κ A ε : ℝ) (hκ : 0 ≤ κ) (hA : 0 ≤ A) (hε : 0 < ε) :
    ∃ x : ℚ, 1 < x ∧ κ * x / (x - 1) + x * A ≤ (√κ + √A) ^ 2 + ε := by
  obtain ⟨δ, hδ, h1, h2⟩ : ∃ δ : ℝ, 0 < δ ∧ δ * √κ ≤ ε / 4 ∧ δ * √A ≤ ε / 4 := by
    refine ⟨ε / 4 / (√κ + √A + 1), by positivity, ?_, ?_⟩ <;>
    · rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      have := Real.sqrt_nonneg κ
      have := Real.sqrt_nonneg A
      nlinarith
  set y : ℝ := (√κ + δ) / (√A + δ) with hy
  have hy0 : 0 < y := by positivity
  obtain ⟨x, x1, x2⟩ := exists_rat_btwn (show 1 + y < 1 + y + ε / 2 / (A + 1) by
    have : 0 < ε / 2 / (A + 1) := by positivity
    linarith)
  have hx : (0 : ℝ) < x - 1 := by linarith
  refine ⟨x, by exact_mod_cast (by linarith : (1 : ℝ) < x), ?_⟩
  have sκ := Real.mul_self_sqrt hκ
  have sA := Real.mul_self_sqrt hA
  have nκ := Real.sqrt_nonneg κ
  have nA := Real.sqrt_nonneg A
  have b1 : κ * x / (x - 1) ≤ κ + √κ * (√A + δ) := by
    have : κ * x / (x - 1) = κ + κ / (x - 1) := by field_simp; ring
    rw [this]
    gcongr
    rw [div_le_iff₀ hx]
    have : √κ * (√A + δ) * y = √κ * (√κ + δ) := by rw [hy]; field_simp
    have h3 : √κ * (√A + δ) * y ≤ √κ * (√A + δ) * (x - 1) := by gcongr; linarith
    nlinarith [mul_nonneg nκ hδ.le]
  have b2 : y * A ≤ (√κ + δ) * √A := by
    rw [hy, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have : 0 ≤ (√κ + δ) * (√A * δ) := by positivity
    nlinarith
  have b3 : ε / 2 / (A + 1) * A ≤ ε / 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  have b4 : (x : ℝ) * A ≤ (1 + y + ε / 2 / (A + 1)) * A := by gcongr
  nlinarith

end Aggregate.Iop.Oracle.Flow
