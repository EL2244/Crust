import Quantum.Proof.WalkDefs
import Quantum.Statement.HashChainRules
/-! # The values lie under those that the tables take -/
noncomputable section
open Classical Finset
namespace Common.Walk
open Compressed
variable {C V B B' B'' : Type} [Fintype C] [Fintype V] [Nonempty V] [Fintype B] [Fintype B'] [Fintype B'']
variable {op : C → Prop} {r r' k : ℕ}

theorem link_le (z : HashChain.Sizes) (c d n : ℕ) (ε E : ℝ) (hγ : 0 ≤ z.γ) (hε : 0 ≤ ε) (hE : ε ≤ E) : linkGain z c d n ε ≤
    √(10 * E * d * c) + ((√(10 * z.R * (z.ν + 2)) + √(10 * z.l * z.ν) / Real.log 2 + √20) * √(d * c) + √(z.ν + 1) * n) *
      √((c + n) * z.γ) := by
  unfold linkGain
  have hX0 : (0:ℝ) ≤ ((c:ℝ) + n) * z.γ := by positivity
  have hD0 : (0:ℝ) ≤ (d:ℝ) * c := by positivity
  have hA : (0:ℝ) ≤ ((z.R:ℝ) + z.l) * z.ν + 2 := by positivity
  have hB : (0:ℝ) ≤ (z.ν:ℝ) + 1 := by positivity
  have e1 : √((((z.R:ℝ) + z.l) * z.ν + 2) * (c + n) * z.γ) = √(((z.R:ℝ) + z.l) * z.ν + 2) * √((c + n) * z.γ) := by
    rw [← Real.sqrt_mul hA]; ring_nf
  have e2 : √(((z.ν:ℝ) + 1) * (c + n) * z.γ) = √((z.ν:ℝ) + 1) * √((c + n) * z.γ) := by
    rw [← Real.sqrt_mul hB]; ring_nf
  rw [e1, e2]
  set X := √(((c:ℝ) + n) * z.γ) with hX
  set D := √((d:ℝ) * c) with hD
  have hXn : 0 ≤ X := Real.sqrt_nonneg _
  have hDn : 0 ≤ D := Real.sqrt_nonneg _
  -- the term with the share
  have t1 : 2 * D * √ε ≤ √(10 * E * d * c) := by
    have h0 : 0 ≤ 2 * D * √ε := by positivity
    rw [← Real.sqrt_sq h0]
    apply Real.sqrt_le_sqrt
    rw [mul_pow, mul_pow, hD, Real.sq_sqrt hD0, Real.sq_sqrt hε]
    nlinarith
  -- the constant of the names
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl1 : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9; norm_num at this; linarith
  have hR : 2 * √((z.R:ℝ) * z.ν) ≤ √(10 * z.R * (z.ν + 2)) := by
    rw [← Real.sqrt_sq (by positivity : (0:ℝ) ≤ 2 * √((z.R:ℝ) * z.ν))]
    apply Real.sqrt_le_sqrt
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    have : (0:ℝ) ≤ z.R := by positivity
    nlinarith
  have hL : 2 * √((z.l:ℝ) * z.ν) ≤ √(10 * z.l * z.ν) / Real.log 2 := by
    rw [le_div_iff₀ hl]
    have s10 : (2:ℝ) ≤ √10 := by
      rw [show (2:ℝ) = √4 by rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by norm_num)
    rw [show (10:ℝ) * z.l * z.ν = 10 * (z.l * z.ν) by ring, Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 10)]
    have h0 : 0 ≤ √((z.l:ℝ) * z.ν) := Real.sqrt_nonneg _
    nlinarith
  have h2 : 2 * √(2:ℝ) ≤ √20 := by
    rw [← Real.sqrt_sq (by positivity : (0:ℝ) ≤ 2 * √(2:ℝ))]
    apply Real.sqrt_le_sqrt
    rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hsum : √(((z.R:ℝ) + z.l) * z.ν + 2) ≤ √((z.R:ℝ) * z.ν) + √((z.l:ℝ) * z.ν) + √2 := by
    have a0 : 0 ≤ √((z.R:ℝ) * z.ν) := Real.sqrt_nonneg _
    have b0 : 0 ≤ √((z.l:ℝ) * z.ν) := Real.sqrt_nonneg _
    have c0 : 0 ≤ √(2:ℝ) := Real.sqrt_nonneg _
    rw [Real.sqrt_le_left (by positivity)]
    have ha := Real.sq_sqrt (by positivity : (0:ℝ) ≤ (z.R:ℝ) * z.ν)
    have hb := Real.sq_sqrt (by positivity : (0:ℝ) ≤ (z.l:ℝ) * z.ν)
    have hc := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
    nlinarith [mul_nonneg a0 b0, mul_nonneg a0 c0, mul_nonneg b0 c0]
  have hK : 2 * √(((z.R:ℝ) + z.l) * z.ν + 2) ≤ √(10 * z.R * (z.ν + 2)) + √(10 * z.l * z.ν) / Real.log 2 + √20 := by
    linarith
  have hm := mul_le_mul_of_nonneg_right hK (mul_nonneg hDn hXn)
  nlinarith [hm, t1]
theorem closed_le (c d ν n m : ℕ) (γ ε : ℝ) (hγ : 0 ≤ γ) (hε : 0 ≤ ε) (h : ν ^ 2 * m ≤ 64 * (c + n)) :
    closedRoot c d ν n m γ ε ≤ √(m * ε + m * (c + n + ν * m) * γ) + 2 * Real.exp 1 * √(10 * d * c * (c + n) * γ) +
      Real.exp 1 * c * √(10 * ν * m * γ) + n * √(10 * (c + n + ν * m) * γ) := by
  unfold closedRoot
  have hR : ((ν:ℝ) ^ 2 * m) ≤ 64 * ((c:ℝ) + n) := by exact_mod_cast h
  have he : (2.7:ℝ) < Real.exp 1 := by have := Real.exp_one_gt_d9; linarith
  have he0 : 0 < Real.exp 1 := Real.exp_pos 1
  -- the first term
  have a1 : √((m:ℝ) * (ε + (c + n) * γ)) ≤ √(m * ε + m * (c + n + ν * m) * γ) := by
    apply Real.sqrt_le_sqrt
    have : (0:ℝ) ≤ m * (ν * m) * γ := by positivity
    nlinarith
  -- the layers
  have a2 : 2 * √((d:ℝ) * c * (2 * (c + n) + ν ^ 2 * m) * γ) ≤ 2 * Real.exp 1 * √(10 * d * c * (c + n) * γ) := by
    have hB : (0:ℝ) ≤ 10 * d * c * (c + n) * γ := by positivity
    rw [show 2 * Real.exp 1 * √(10 * (d:ℝ) * c * (c + n) * γ) = 2 * √(Real.exp 1 ^ 2 * (10 * d * c * (c + n) * γ)) by
      rw [Real.sqrt_mul (sq_nonneg (Real.exp 1)), Real.sqrt_sq he0.le]; ring]
    have : √((d:ℝ) * c * (2 * (c + n) + ν ^ 2 * m) * γ) ≤ √(Real.exp 1 ^ 2 * (10 * d * c * (c + n) * γ)) := by
      apply Real.sqrt_le_sqrt
      have hdc : (0:ℝ) ≤ d * c * γ := by positivity
      have hcn : (0:ℝ) ≤ c + n := by positivity
      have e2 : (7:ℝ) ≤ Real.exp 1 ^ 2 := by nlinarith
      have s1 : (d:ℝ) * c * (2 * (c + n) + ν ^ 2 * m) * γ ≤ (d * c * γ) * (66 * (c + n)) := by
        have : (2 * ((c:ℝ) + n) + ν ^ 2 * m) ≤ 66 * (c + n) := by linarith
        calc (d:ℝ) * c * (2 * (c + n) + ν ^ 2 * m) * γ = (d * c * γ) * (2 * (c + n) + ν ^ 2 * m) := by ring
          _ ≤ (d * c * γ) * (66 * (c + n)) := mul_le_mul_of_nonneg_left this hdc
      have s2 : (d * c * γ) * (66 * ((c:ℝ) + n)) ≤ Real.exp 1 ^ 2 * (10 * d * c * (c + n) * γ) := by
        have : (0:ℝ) ≤ (d * c * γ) * (c + n) := mul_nonneg hdc hcn
        nlinarith
      linarith
    linarith
  -- the classical calls
  have a3 : (n:ℝ) * √((c + n + ν * m) * γ) ≤ n * √(10 * (c + n + ν * m) * γ) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.sqrt_le_sqrt
    have : (0:ℝ) ≤ (c + n + ν * m) * γ := by positivity
    nlinarith
  have a4 : 0 ≤ Real.exp 1 * c * √(10 * ν * m * γ) := by positivity
  linarith
theorem collideUnder : Quantum.CollideUnder := by
  intro c δ n γ hc hδ hn hγ
  unfold Quantum.collisionBound
  have hs : √(2 * δ * c) ≤ 3 / 2 * √(δ * c) := by
    rw [show 2 * δ * c = 2 * (δ * c) by ring, Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
    have : √(2:ℝ) ≤ 3 / 2 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    exact mul_le_mul_of_nonneg_right this (Real.sqrt_nonneg _)
  have h0 : 0 ≤ √(δ * c) := Real.sqrt_nonneg _
  have h1 : 0 ≤ 2 * √(2 * δ * c) + n := by positivity
  have h2 : 2 * √(2 * δ * c) + n ≤ 3 * (√(δ * c) + n) := by linarith
  have h3 : (2 * √(2 * δ * c) + n) ^ 2 ≤ 9 * (√(δ * c) + n) ^ 2 := by nlinarith
  have he : (9:ℝ) ≤ 40 * Real.exp 2 := by
    have := Real.add_one_le_exp (2:ℝ); linarith
  have hX : 0 ≤ (c + n) * γ := by positivity
  have hY : 0 ≤ (√(δ * c) + n) ^ 2 := by positivity
  calc (2 * √(2 * δ * c) + n) ^ 2 * ((c + n) * γ) ≤ 9 * (√(δ * c) + n) ^ 2 * ((c + n) * γ) :=
        mul_le_mul_of_nonneg_right h3 hX
    _ ≤ 40 * Real.exp 2 * (√(δ * c) + n) ^ 2 * ((c + n) * γ) := by
        apply mul_le_mul_of_nonneg_right _ hX; exact mul_le_mul_of_nonneg_right he hY
    _ = 40 * Real.exp 2 * γ * (c + n) * (√(δ * c) + n) ^ 2 := by ring
/-- The roots of the walk are the values of the rules. -/
theorem collide_eq (c d n : ℕ) (γ : ℝ) (hγ : 0 ≤ γ) : collideRoot c d n γ ^ 2 = Quantum.collisionBound c d n γ := by
  unfold collideRoot Quantum.collisionBound
  have h1 : (0:ℝ) ≤ 2 * (d:ℝ) * c := by positivity
  have h2 : (0:ℝ) ≤ ((c:ℝ) + n) * γ := by positivity
  have e1 : √(2 * (d:ℝ) * c * (c + n) * γ) = √(2 * (d:ℝ) * c) * √((c + n) * γ) := by
    rw [← Real.sqrt_mul h1]; ring_nf
  rw [e1, show 2 * (√(2 * (d:ℝ) * c) * √((c + n) * γ)) + n * √((c + n) * γ) =
    (2 * √(2 * (d:ℝ) * c) + n) * √((c + n) * γ) by ring, mul_pow, Real.sq_sqrt h2]
theorem link_eq (z : HashChain.Sizes) (c d n m : ℕ) (ε : ℝ) : linkRoot z c d n m ε ^ 2 = Quantum.chainBound z ε c d n m := by
  have hA : (0:ℝ) ≤ ((z.R:ℝ) + z.l) * z.ν + 2 := by positivity
  have hB : (0:ℝ) ≤ (z.ν:ℝ) + 1 := by positivity
  have e1 : √((((z.R:ℝ) + z.l) * z.ν + 2) * (c + n) * z.γ) = √(((z.R:ℝ) + z.l) * z.ν + 2) * √((c + n) * z.γ) := by
    rw [← Real.sqrt_mul hA]; ring_nf
  have e2 : √(((z.ν:ℝ) + 1) * (c + n) * z.γ) = √((z.ν:ℝ) + 1) * √((c + n) * z.γ) := by
    rw [← Real.sqrt_mul hB]; ring_nf
  have g : linkGain z c d n ε = 2 * √((d:ℝ) * c) * (√ε + √(((z.R:ℝ) + z.l) * z.ν + 2) * √((c + n) * z.γ)) +
      n * √((z.ν:ℝ) + 1) * √((c + n) * z.γ) := by
    unfold linkGain; rw [e1, e2]; ring
  simp only [linkRoot, Quantum.chainBound, g]
theorem closed_eq (c d ν n m : ℕ) (γ ε : ℝ) : closedRoot c d ν n m γ ε ^ 2 = Quantum.closedChainBound ν γ ε c d n m := by
  simp only [closedRoot, Quantum.closedChainBound]
end Common.Walk
