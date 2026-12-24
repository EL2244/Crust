import Moulin.Proof.Renyi.AdSpec
import Moulin.Proof.Renyi.AsmSpec
open Moulin.Proof.Renyi

open MeasureTheory ProbabilityTheory Matrix Finset
open scoped ENNReal

namespace MoulinTracked.Proof.Signs

open Moulin.Proof.Renyi.Ad

structure NormP (P : Type) where
  q : ℕ → P → ℕ
  N : ℕ → P → ℝ
  qc : P → ℕ
  Nc : P → ℝ
  qt : P → ℕ
  Nt : P → ℝ
  NA : ℝ
  xs : ℝ

def ncOf {P : Type} (q : P → ℕ) (N : P → ℝ) : NormC P := ⟨q, N, ∅, fun _ => 0, 1⟩

structure Close2G {P : Type} [Fintype P] (n a2 : ℕ) (gb cb ρ0 : ℝ) (c : StepC) (np : NormP P)
    (s0 σ eps : ℝ) where
  (η1 η μ ω eb mc sW χ α1 α2 α3 Lo sr : ℝ)
  (tc tt : P → ℝ)
  ns : ℕ
  t : ℕ → P → ℝ
  Wc : ℕ → ℝ
  θ : ℕ → ℕ
  del : ℕ → ℝ
  gb_nonneg : 0 ≤ gb
  gb_lt : gb < 1
  cb_lt : cb < 1
  signs : 0 ≤ c.β ∧ 0 ≤ c.gam ∧ 0 ≤ c.μ1 ∧ 0 ≤ c.m1c ∧ 0 ≤ c.m2c ∧ 0 ≤ c.m1r ∧ 0 ≤ c.m2r ∧
    0 ≤ c.m1t ∧ 0 ≤ c.m2t ∧ 0 ≤ mc ∧ 0 < np.NA ∧ 0 < sW ∧ 0 < μ ∧ 0 < α1 ∧ 0 < α2 ∧ 0 < α3
  q_pos : ∀ i π, 1 ≤ np.q i π
  N_pos : ∀ i π, 0 < np.N i π
  qc_pos : ∀ π, 1 ≤ np.qc π
  Nc_pos : ∀ π, 0 < np.Nc π
  qt_pos : ∀ π, 1 ≤ np.qt π
  Nt_pos : ∀ π, 0 < np.Nt π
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
  hdel : ∀ i ≤ ns, eb ^ (θ i * (θ i + 1) / 2) / Wc i ^ θ i +
    ∑ π, (Wc i * ω ^ (2 * np.q i π) + 1) * (np.N i π / t i π) ^ (2 * np.q i π) ≤ del i
  hsW : Wc 0 ≤ sW ^ 2
  xs_nn : 0 ≤ np.xs
  hχ : μ + np.xs + (ω * sW + 1) * np.NA ≤ χ
  hα1 : χ ^ 2 ≤ α1 ^ 2 * (1 - ∑ π, t 0 π)
  hL : 0 < Lo ∧ Dsh (∑ π, t 0 π) μ (η + n * mc) ≤ 1 ∧
    Lo ≤ (1 - ∑ π, t 0 π) * (1 - Dsh (∑ π, t 0 π) μ (η + n * mc)) ^ (a2 + 2)
  hsr : 0 ≤ sr ∧ (a2 + 2) * (a2 + 1) / 2 * (1 + Dsh (∑ π, t 0 π) μ (η + n * mc)) ^ a2 *
      ((α1 + α2 + α3) / α2 * (1 + Dsh (∑ π, t 0 π) μ 0)) *
      (((1 + η) ^ 2 * ρ0 ^ 2 * c.m1r + 4 * η * c.m1c) * (1 + μ + ∑ π, tc π)) ≤ sr * Lo
  hα3 : (n * mc * (1 + η) * (1 + μ + ∑ π, t 0 π)) ^ 2 ≤ α3 ^ 2 * (1 - ∑ π, t 0 π)
  hs0 : 1 + del 0 + (a2 + 2) * (n * (((1 + η) * c.m2c + mc) * zOf (ncOf np.qc np.Nc) ω eb tc) +
        (1 + 2 * ∑ π, t ns π) * del ns) +
      (a2 + 2) * (a2 + 1) / 2 *
        (((α1 + α2 + α3) * (α1 + α3) + (α1 + α2 + α3) / α2 * (1 + Dsh (∑ π, t 0 π) μ 0) *
            (n * (((1 + η) ^ 2 * ρ0 ^ 2 * c.m2r + 4 * η * c.m2c) * zOf (ncOf np.qc np.Nc) ω eb tc))) *
            (1 + Dsh (∑ π, t 0 π) μ (η + n * mc)) ^ a2 +
          ∑ i ∈ range ns, del i * (1 + ∑ π, t (i + 1) π) *
            Dsh (∑ π, t (i + 1) π) μ (η + n * mc) ^ 2 *
            (1 + Dsh (∑ π, t (i + 1) π) μ (η + n * mc)) ^ a2) ≤ s0
  hσ : (1 + mc) ^ (a2 + 2) * (1 + sr) ≤ σ
  heps : (1 + η) * ((1 + μ + 2 * ∑ π, t ns π) * del ns +
        (∑ π, t ns π) * (eb ^ ((θ ns + 1) * (θ ns + 2) / 2) / Wc ns ^ θ ns)) +
      n * ((1 + η) * (c.m1t * (1 + μ + ∑ π, tt π) + c.m2t * zOf (ncOf np.qt np.Nt) ω eb tt)) ≤ eps

end MoulinTracked.Proof.Signs
