import Mathlib
/-! The step inequality from the two walk bounds of Step; the large-shift bound as a ratio; constants; sum over levels.
Worlds are finite; mu is the (sub-probability) weight of the world restricted to A*; nu is the law of rho,
drawn independently of the world (product weight). -/
open Finset
namespace LevelStep
variable {Ω P Y H : Type*} [Fintype Ω] [Fintype P] [AddCommGroup Y]
open Classical

noncomputable def Pr (μ : Ω → ℝ) (A : Ω → Prop) : ℝ := ∑ ω, if A ω then μ ω else 0

structure Step (Ω P Y H : Type*) [Fintype Ω] [Fintype P] [AddCommGroup Y] where
  μ : Ω → ℝ
  ν : P → ℝ
  μ0 : ∀ ω, 0 ≤ μ ω
  ν0 : ∀ ρ, 0 ≤ ν ρ
  ν1 : ∑ ρ, ν ρ = 1
  act : P → H → Y
  g0 : Y → ℝ
  g1 : Y → ℝ
  g0n : ∀ y, 0 ≤ g0 y
  Sm : H → Prop
  Close : Y → Prop
  δ : ℝ
  δ0 : 0 ≤ δ
  δ1 : δ < 1
  g1le : ∀ y, g1 y ≤ 1
  mult_walk_bound : ∀ y ξ η, Sm η → Close ξ → 1 - g0 (y + ξ) ≤ (1 + δ) * ∑ ρ, ν ρ * (1 - g1 (y + act ρ η))
  large_noise_bound : ∀ y η, ¬ Sm η → ∑ ρ, ν ρ * g1 (y + act ρ η) ≤ δ
  valid0 : Ω → Prop
  valid1 : Ω → Prop
  y : Ω → Y
  η : Ω → H
  eps0 : Ω → Y

namespace Step
variable (S : Step Ω P Y H)
noncomputable def Ψ0 (ω : Ω) : ℝ := if S.valid0 ω then 1 - S.g0 (S.eps0 ω) else 1
noncomputable def Ψ1 (ω : Ω) (ρ : P) : ℝ :=
  if S.valid1 ω then 1 - S.g1 (S.y ω + S.act ρ (S.η ω)) else 1
noncomputable def EΨ1 (ω : Ω) : ℝ := ∑ ρ, S.ν ρ * S.Ψ1 ω ρ
noncomputable def P0 : ℝ := ∑ ω, S.μ ω * S.Ψ0 ω
noncomputable def P1 : ℝ := ∑ ω, S.μ ω * S.EΨ1 ω
def Fstar (ω : Ω) : Prop :=
  S.valid1 ω ∧ S.Sm (S.η ω) ∧ ¬ (S.valid0 ω ∧ S.Close (S.eps0 ω - S.y ω))
def Nbad (ω : Ω) : Prop := S.valid1 ω ∧ ¬ S.Sm (S.η ω)

lemma Ψ0_le (ω) : S.Ψ0 ω ≤ 1 := by
  unfold Ψ0; split_ifs; · linarith [S.g0n (S.eps0 ω)]
  · rfl
lemma E_nonneg (ω) : 0 ≤ S.EΨ1 ω := by
  refine sum_nonneg fun ρ _ => mul_nonneg (S.ν0 ρ) ?_
  unfold Ψ1; split_ifs; · linarith [S.g1le (S.y ω + S.act ρ (S.η ω))]
  · norm_num
lemma E_bad (ω) (h : S.Nbad ω) : 1 - S.δ ≤ S.EΨ1 ω := by
  have := S.large_noise_bound (S.y ω) _ h.2
  simp only [EΨ1, Ψ1, h.1, ite_true, mul_sub, sum_sub_distrib, mul_one, S.ν1]; linarith

/-- Off F*, with the sharp factor 1/(1-δ). -/
theorem pointwise (ω) (h : ¬ S.Fstar ω) : S.Ψ0 ω ≤ S.EΨ1 ω / (1 - S.δ) := by
  have d : 0 < 1 - S.δ := by linarith [S.δ1]
  have e0 := S.E_nonneg ω
  have le1 := S.Ψ0_le ω
  have hδ := S.δ0
  by_cases v1 : S.valid1 ω
  · by_cases sm : S.Sm (S.η ω)
    · have : S.valid0 ω ∧ S.Close (S.eps0 ω - S.y ω) := by
        by_contra c; exact h ⟨v1, sm, c⟩
      have w := S.mult_walk_bound (S.y ω) _ _ sm this.2
      rw [add_sub_cancel] at w
      have e : S.EΨ1 ω = ∑ ρ, S.ν ρ * (1 - S.g1 (S.y ω + S.act ρ (S.η ω))) := by
        simp [EΨ1, Ψ1, v1]
      rw [← e] at w
      have : (1 + S.δ) * S.EΨ1 ω ≤ S.EΨ1 ω / (1 - S.δ) := by
        rw [le_div_iff₀ d]; nlinarith [mul_nonneg (mul_nonneg hδ hδ) e0]
      clear e; simp only [Ψ0, *, ite_true]; linarith
    · have := S.E_bad ω ⟨v1, sm⟩
      have : 1 ≤ S.EΨ1 ω / (1 - S.δ) := by rw [le_div_iff₀ d]; linarith
      linarith
  · have e : S.EΨ1 ω = 1 := by simp [EΨ1, Ψ1, v1, S.ν1]
    have : 1 ≤ S.EΨ1 ω / (1 - S.δ) := by rw [le_div_iff₀ d]; linarith
    linarith

theorem step : S.P0 ≤ S.P1 / (1 - S.δ) + Pr S.μ S.Fstar := by
  have d : 0 < 1 - S.δ := by linarith [S.δ1]
  unfold P0 P1 Pr
  rw [sum_div, ← sum_add_distrib]
  refine sum_le_sum fun ω _ => ?_
  have m := S.μ0 ω
  rw [mul_div_assoc]
  split_ifs with h
  · have := mul_le_mul_of_nonneg_left (S.Ψ0_le ω) m
    have := mul_nonneg m (div_nonneg (S.E_nonneg ω) d.le)
    linarith
  · have := mul_le_mul_of_nonneg_left (S.pointwise ω h) m
    linarith

theorem bad_le : Pr S.μ S.Nbad ≤ S.P1 / (1 - S.δ) := by
  have d : 0 < 1 - S.δ := by linarith [S.δ1]
  unfold P1 Pr
  rw [sum_div]
  refine sum_le_sum fun ω _ => ?_
  have m := S.μ0 ω
  rw [le_div_iff₀ d]
  split_ifs with h
  · exact mul_le_mul_of_nonneg_left (S.E_bad ω h) m
  · simpa using mul_nonneg m (S.E_nonneg ω)

/-- If F* has weight ≤ k·δ/(1-δ)·Pr[N] + err then the factor is 1/(1-δ) + kδ/(1-δ)². -/
theorem step_k (k err : ℝ) (hk : 0 ≤ k)
    (hF : Pr S.μ S.Fstar ≤ k * (S.δ / (1 - S.δ)) * Pr S.μ S.Nbad + err) :
    S.P0 ≤ (1 / (1 - S.δ) + k * S.δ / (1 - S.δ)^2) * S.P1 + err := by
  have d : 0 < 1 - S.δ := by linarith [S.δ1]
  have a := S.step
  have b := mul_le_mul_of_nonneg_left S.bad_le (mul_nonneg hk (div_nonneg S.δ0 d.le))
  have e : (1 / (1 - S.δ) + k * S.δ / (1 - S.δ)^2) * S.P1
      = S.P1 / (1 - S.δ) + k * (S.δ / (1 - S.δ)) * (S.P1 / (1 - S.δ)) := by field_simp
  linarith

end Step

/-- the factor is at most 1 + cδ -/
theorem const (δ k c δm : ℝ) (h0 : 0 ≤ δ) (h : δ ≤ δm) (h1 : δm < 1) (hk : 0 ≤ k)
    (hc : (1 - δm) + k ≤ c * (1 - δm)^2) : 1 / (1 - δ) + k * δ / (1 - δ)^2 ≤ 1 + c * δ := by
  have d : 0 < 1 - δ := by linarith
  have dm : 0 < 1 - δm := by linarith
  have a : 1 / (1 - δ) ≤ 1 / (1 - δm) := by gcongr
  have b : k / (1 - δ)^2 ≤ k / (1 - δm)^2 := by gcongr
  have c' : 1 / (1 - δm) + k / (1 - δm)^2 ≤ c := by
    have : 1 / (1 - δm) + k / (1 - δm)^2 = ((1 - δm) + k) / (1 - δm)^2 := by field_simp
    rw [this, div_le_iff₀ (by positivity)]; exact hc
  have e : 1 / (1 - δ) + k * δ / (1 - δ)^2 = 1 + (1 / (1 - δ) + k / (1 - δ)^2) * δ := by
    field_simp; ring
  rw [e]; nlinarith

/-- the factor of Section F.4 -/
theorem step_factor (S : Step Ω P Y H) (err : ℝ) (hδ : S.δ ≤ 1/100)
    (hF : Pr S.μ S.Fstar ≤ 2 * (S.δ / (1 - S.δ)) * Pr S.μ S.Nbad + err) : S.P0 ≤ (1 + 3.1 * S.δ) * S.P1 + err := by
  have a := S.step_k 2 err (by norm_num) hF
  have p : 0 ≤ S.P1 := sum_nonneg fun ω _ => mul_nonneg (S.μ0 ω) (S.E_nonneg ω)
  have b := mul_le_mul_of_nonneg_right (const S.δ 2 3.1 _ S.δ0 hδ (by norm_num) (by norm_num) (by norm_num)) p
  linarith

/-- the large-shift bound as a ratio: world independent of gam. -/
theorem large_shift_ratio (μ : Ω → ℝ) (μ0 : ∀ ω, 0 ≤ μ ω) (ν : P → ℝ) (ν1 : ∑ γ, ν γ = 1)
    (Large : Ω → Prop) (In : Ω → P → Prop) (δ : ℝ) (δ1 : δ < 1)
    (large_shift_bound : ∀ ω, Large ω → Pr ν (In ω) ≤ δ) :
    Pr (fun p : Ω × P => μ p.1 * ν p.2) (fun p => Large p.1 ∧ In p.1 p.2)
      ≤ δ / (1 - δ) * Pr (fun p : Ω × P => μ p.1 * ν p.2) (fun p => Large p.1 ∧ ¬ In p.1 p.2) := by
  have d : 0 < 1 - δ := by linarith
  unfold Pr
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, mul_sum]
  refine sum_le_sum fun ω _ => ?_
  by_cases L : Large ω
  · have w := large_shift_bound ω L
    have t : Pr ν (In ω) + Pr ν (fun γ => ¬ In ω γ) = 1 := by
      unfold Pr; rw [← sum_add_distrib, ← ν1]
      refine sum_congr rfl fun γ _ => ?_
      by_cases c : In ω γ <;> simp [c]
    have e (A : P → Prop) (inst : ∀ γ, Decidable (Large ω ∧ A γ)) :
        ∑ γ, (if Large ω ∧ A γ then μ ω * ν γ else 0) = μ ω * Pr ν A := by
      unfold Pr; rw [mul_sum]
      refine sum_congr rfl fun γ _ => ?_
      by_cases c : A γ <;> simp [c, L]
    refine (e (In ω) _).trans_le (le_of_le_of_eq ?_ (congrArg _ (e (fun γ => ¬ In ω γ) _).symm))
    rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (μ0 ω)
    rw [div_mul_eq_mul_div, le_div_iff₀ d]
    have : Pr ν (fun γ => ¬ In ω γ) = 1 - Pr ν (In ω) := by linarith
    rw [this]; linarith
  · simp [L]

/-- Sum over levels; P_D ≤ fin is allowed. -/
theorem levels (p : ℕ → ℝ) (D : ℕ) (a err fin : ℝ) (ha : 0 ≤ a) (he : 0 ≤ err) (hf : 0 ≤ fin)
    (h : ∀ i < D, p i ≤ (1 + a) * p (i + 1) + err) (hD : p D ≤ fin) :
    p 0 ≤ Real.exp (a * D) * (D * err + fin) := by
  have k : ∀ j ≤ D, p (D - j) ≤ Real.exp (a * j) * (j * err + fin) := by
    intro j
    induction j with
    | zero => intro _; simpa using hD
    | succ j ih =>
      intro hj
      have i1 := ih (by omega)
      have s := h (D - (j + 1)) (by omega)
      rw [show D - (j + 1) + 1 = D - j by omega] at s
      have e1 : 1 + a ≤ Real.exp a := by linarith [Real.add_one_le_exp a]
      have e2 : 1 ≤ Real.exp (a * j) := Real.one_le_exp (by positivity)
      have X : 0 ≤ Real.exp (a * j) * (j * err + fin) := by positivity
      push_cast
      rw [mul_add a, mul_one, Real.exp_add]
      have := mul_le_mul_of_nonneg_left i1 (show 0 ≤ 1 + a by linarith)
      have := mul_le_mul_of_nonneg_right e1 X
      have : err ≤ Real.exp (a * j) * Real.exp a * err := by
        have : 1 ≤ Real.exp (a * j) * Real.exp a := by nlinarith
        nlinarith
      nlinarith
  simpa using k D le_rfl

end LevelStep
#print axioms LevelStep.step_factor
#print axioms LevelStep.large_shift_ratio
#print axioms LevelStep.levels
