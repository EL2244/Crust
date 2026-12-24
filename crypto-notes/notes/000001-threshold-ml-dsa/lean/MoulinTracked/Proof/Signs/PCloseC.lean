import MoulinTracked.Proof.Signs.PCloseA
import MoulinTracked.Proof.Signs.PCloseB
open Moulin.Proof.Renyi

open MeasureTheory ProbabilityTheory Matrix Finset
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace MoulinTracked.Proof.Signs

open Moulin.Proof.Renyi.Ad

variable {P : Type} [Fintype P] {𝔄 : Type} [Fintype 𝔄]

structure CloseP (P : Type) [Fintype P] (n a2 : ℕ) (gb cb ρ0 : ℝ) (c : StepC) (s0 σ eps : ℝ) where
  (η1 η μ ω eb mc sW α3 Lo sr κ lam : ℝ)
  (tc tt : P → ℝ)
  ns : ℕ
  t : ℕ → P → ℝ
  Wc : ℕ → ℝ
  θ : ℕ → ℕ
  q : ℕ → P → ℕ
  qc : P → ℕ
  qt : P → ℕ
  N : ℕ → P → ℝ
  Nc : P → ℝ
  Nt : P → ℝ
  NA : ℝ
  xs : ℝ
  gb_nonneg : 0 ≤ gb
  gb_lt : gb < 1
  cb_lt : cb < 1
  signs : 0 ≤ c.β ∧ 0 ≤ c.gam ∧ 0 ≤ c.μ1 ∧ 0 ≤ c.m1c ∧ 0 ≤ c.m2c ∧ 0 ≤ c.m1r ∧ 0 ≤ c.m2r ∧
    0 ≤ c.m1t ∧ 0 ≤ c.m2t ∧ 0 ≤ mc ∧ 0 < NA ∧ 0 < xs ∧ 0 < sW ∧ 0 < μ ∧ 0 < α3 ∧ 0 < κ ∧ 0 < lam ∧
    0 ≤ η ∧ 0 ≤ ω
  q_pos : ∀ i π, 1 ≤ q i π
  N_pos : ∀ i π, 0 < N i π
  qc_pos : ∀ π, 1 ≤ qc π
  Nc_pos : ∀ π, 0 < Nc π
  qt_pos : ∀ π, 1 ≤ qt π
  Nt_pos : ∀ π, 0 < Nt π
  hη1 : ρ0 ≤ η1 ∧ ρ0 * cb ≤ η1 * (1 - cb) ∧ (1 + η1) ^ n ≤ 1 + η ∧ η + n * mc ≤ 1 / 2
  hμ : (1 + c.μ1) ^ n ≤ 1 + μ
  hω : c.ω1 ^ n ≤ ω
  heb : Real.exp (n * c.β) ≤ eb
  tc_pos : ∀ π, 0 < tc π
  tt_pos : ∀ π, 0 < tt π
  tc_lt : ∑ π, tc π < 1
  hmc : c.m1c * (1 + η) * (1 + ∑ π, tc π) ≤ mc * (1 - η) * (1 - ∑ π, tc π)
  t_pos : ∀ i π, 0 < t i π
  t_mono : ∀ π, Monotone fun i => t i π
  W_mono : Monotone Wc
  W_one : 1 ≤ Wc 0
  tau_lt : ∑ π, t ns π < 1 / 2
  hsW : Wc 0 ≤ sW ^ 2
  hL : 0 < Lo ∧ Dsh (∑ π, t 0 π) μ (η + n * mc) ≤ 1 ∧
    Lo ≤ (1 - ∑ π, t 0 π) * (1 - Dsh (∑ π, t 0 π) μ (η + n * mc)) ^ (a2 + 2)
  hsr : 0 ≤ sr ∧ (a2 + 2) * (a2 + 1) / 2 * (1 + Dsh (∑ π, t 0 π) μ (η + n * mc)) ^ a2 *
      ((1 + κ) / κ * (1 + Dsh (∑ π, t 0 π) μ 0)) *
      (((1 + η) ^ 2 * ρ0 ^ 2 * c.m1r + 4 * η * c.m1c) * (1 + μ + ∑ π, tc π)) ≤ sr * Lo
  hα3 : (n * mc * (1 + η) * (1 + μ + ∑ π, t 0 π)) ^ 2 ≤ α3 ^ 2 * (1 - ∑ π, t 0 π)
  hs0 : s0G n a2 ρ0 c η μ mc ns t (delE eb ω Wc θ q t N) (zOf (ncOf qc Nc) ω eb tc)
      ((1 + κ) * ((1 + lam) * ((μ + xs + (ω * sW + 1) * NA) ^ 2 / (1 - ∑ π, t 0 π)) +
        (1 + 1 / lam) * α3 ^ 2)) ((1 + κ) / κ) ≤ s0
  hσ : (1 + mc) ^ (a2 + 2) * (1 + sr) ≤ σ
  heps : epsG n c η μ eb ns t Wc θ tt (delE eb ω Wc θ q t N ns) (zOf (ncOf qt Nt) ω eb tt) ≤ eps

lemma E_delE (u : 𝔄 → ℝ) (hu : ∑ x, u x = 1) (eb ω : ℝ) (Wc : ℕ → ℝ) (θ : ℕ → ℕ) (q : ℕ → P → ℕ)
    (t : ℕ → P → ℝ) (Nx : 𝔄 → ℕ → P → ℝ) (N : ℕ → P → ℝ) (i : ℕ) (hW : 0 ≤ Wc i)
    (ht : ∀ π, 0 < t i π) (hE : ∀ π, ∑ x, u x * Nx x i π ^ (2 * q i π) ≤ N i π ^ (2 * q i π)) :
    ∑ x, u x * delE eb ω Wc θ q t (Nx x) i ≤ delE eb ω Wc θ q t N i := by
  unfold delE
  have e : ∀ x, u x * (eb ^ (θ i * (θ i + 1) / 2) / Wc i ^ θ i +
      ∑ π, (Wc i * ω ^ (2 * q i π) + 1) * (Nx x i π / t i π) ^ (2 * q i π)) =
      eb ^ (θ i * (θ i + 1) / 2) / Wc i ^ θ i * u x +
      ∑ π, (Wc i * ω ^ (2 * q i π) + 1) / t i π ^ (2 * q i π) * (u x * Nx x i π ^ (2 * q i π)) :=
    fun x => by
      rw [mul_add, mul_sum]
      congr 1
      · ring
      · exact sum_congr rfl fun π _ => by rw [div_pow]; have := pow_pos (ht π) (2 * q i π); field_simp
  simp only [e, sum_add_distrib, ← mul_sum, hu, mul_one]
  rw [sum_comm]
  refine add_le_add le_rfl (sum_le_sum fun π _ => ?_)
  rw [← mul_sum, div_pow]
  have hc : 0 ≤ (Wc i * ω ^ (2 * q i π) + 1) / t i π ^ (2 * q i π) := by
    have := pow_pos (ht π) (2 * q i π)
    have : 0 ≤ ω ^ (2 * q i π) := (even_two_mul _).pow_nonneg ω
    positivity
  calc (Wc i * ω ^ (2 * q i π) + 1) / t i π ^ (2 * q i π) * ∑ x, u x * Nx x i π ^ (2 * q i π)
      ≤ (Wc i * ω ^ (2 * q i π) + 1) / t i π ^ (2 * q i π) * N i π ^ (2 * q i π) :=
        mul_le_mul_of_nonneg_left (hE π) hc
    _ = _ := by ring

lemma sq_add_le' {a b l : ℝ} (hl : 0 < l) : (a + b) ^ 2 ≤ (1 + l) * a ^ 2 + (1 + 1 / l) * b ^ 2 := by
  have h : 0 ≤ (l * a - b) ^ 2 / l := div_nonneg (sq_nonneg _) hl.le
  have e : (1 + l) * a ^ 2 + (1 + 1 / l) * b ^ 2 - (a + b) ^ 2 = (l * a - b) ^ 2 / l := by
    field_simp; ring
  linarith

end MoulinTracked.Proof.Signs
