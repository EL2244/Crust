import Moulin.Proof.Renyi.AdSpec
import Moulin.Proof.Renyi.AsmSpec

open MeasureTheory ProbabilityTheory Matrix Finset
open scoped ENNReal

namespace Moulin.Proof.Renyi.Ad

variable {Ξ : Type} [Fintype Ξ] {ι : Type} [Fintype ι] [DecidableEq ι]
variable {J : Type} [Fintype J] [DecidableEq J] {V : Type} {Y : Layout ι J}

def Inc (A : Acts Y V) (f : St ι J V → ℝ) (c k : ℝ) : Prop :=
  ∃ X : St ι J V → ℝ, (∀ d, Measurable fun y => X (d, y)) ∧
    (∀ s j a, s.1 j = none → Integrable (fun z => X (accU Y s j a z)) (γ ι)) ∧
    (∀ s j a, s.1 j = none → Estep A X s j a ≤ X s + k) ∧ (∀ s, f s ≤ X s) ∧ X (init ι J V) ≤ c

def SpecRhoInc (Ξ ι J V : Type) [Fintype Ξ] [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J] :
    Prop :=
  ∀ (Y : Layout ι J) (S : Src Ξ ι) (ρ bb Smax cap gb cb ρ0 η1 η μ ω eb mc : ℝ)
    (A : Acts Y V) (c : StepC) (P : Type) [Fintype P] (nc : NormC P) (G : P → (ι → ℝ) → ℝ)
    (tc tt : P → ℝ), 0 < ρ → ρ < 1 → gb < 1 → cb < 1 → 0 ≤ ρ0 →
    Gate ρ bb Smax cap gb cb ρ0 A → StepOK ρ Smax cap gb ρ0 A c →
    (∀ π, Tame (G π)) → (∀ y, S.F ρ y = 1 + ∑ π, G π y) → (∀ π, 1 ≤ nc.q π) → (∀ π, 0 < nc.N π) →
    (∀ π, ∫ y, G π y ^ (2 * nc.q π) ∂(γ ι) ≤ nc.N π ^ (2 * nc.q π)) →
    ρ0 ≤ η1 → ρ0 * cb ≤ η1 * (1 - cb) → (1 + η1) ^ Fintype.card J ≤ 1 + η → η < 1 →
    0 ≤ c.μ1 → (1 + c.μ1) ^ Fintype.card J ≤ 1 + μ → c.ω1 ^ Fintype.card J ≤ ω →
    0 ≤ c.β → Real.exp (Fintype.card J * c.β) ≤ eb →
    0 ≤ c.m1c → 0 ≤ c.m2c → 0 ≤ c.m1r → 0 ≤ c.m2r → 0 ≤ c.m1t → 0 ≤ c.m2t →
    (∀ π, 0 < tc π) → (∀ π, 0 < tt π) → ∑ π, tc π < 1 → 0 ≤ mc →
    c.m1c * (1 + η) * (1 + ∑ π, tc π) ≤ mc * (1 - η) * (1 - ∑ π, tc π) →
    Inc A (fun s => (RR S ρ Smax cap gb ρ0 A s - PP ρ Smax gb A (S.F ρ) s) ^ 2 /
        PP ρ Smax gb A (S.F ρ) s)
      (Fintype.card J * (((1 + η) ^ 2 * ρ0 ^ 2 * c.m2r + 4 * η * c.m2c) * zOf nc ω eb tc))
      (((1 + η) ^ 2 * ρ0 ^ 2 * c.m1r + 4 * η * c.m1c) * (1 + μ + ∑ π, tc π))

structure Close2 {P : Type} [Fintype P] (n H a2 : ℕ) (gb cb ρ0 : ℝ) (c : StepC) (nc : NormC P)
    (s0 σ eps : ℝ) where
  (η1 η μ ω eb mc sW χ α1 α2 α3 Lo sr : ℝ)
  (tc tt : P → ℝ)
  ns : ℕ
  t : ℕ → P → ℝ
  Wc : ℕ → ℝ
  θ : ℕ → ℕ
  del : ℕ → ℝ
  (ch la lam2 ξ : ℕ → ℝ)
  gb_nonneg : 0 ≤ gb
  gb_lt : gb < 1
  cb_lt : cb < 1
  signs : 0 ≤ c.β ∧ 0 ≤ c.gam ∧ 0 ≤ c.μ1 ∧ 0 ≤ c.m1c ∧ 0 ≤ c.m2c ∧ 0 ≤ c.m1r ∧ 0 ≤ c.m2r ∧
    0 ≤ c.m1t ∧ 0 ≤ c.m2t ∧ 0 ≤ mc ∧ 0 < nc.NA ∧ 0 < sW ∧ 0 < μ ∧ 0 < α1 ∧ 0 < α2 ∧ 0 < α3
  q_pos : ∀ π, 1 ≤ nc.q π
  N_pos : ∀ π, 0 < nc.N π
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
    ∑ π, (Wc i * ω ^ (2 * nc.q π) + 1) * (nc.N π / t i π) ^ (2 * nc.q π) ≤ del i
  hsW : Wc 0 ≤ sW ^ 2
  hξ : ∀ k ∈ nc.K1, Real.cosh √(c.β * k) ≤ ch k ∧ 0 < la k ∧ c.ω1 ^ 2 ≤ lam2 k ∧
    gb * (2 * ch k ^ 2 - 1) + (1 - gb) * c.ω1 ^ 2 ≤ lam2 k ∧ 0 < ξ k ∧
    xiSq n H k c.β gb c.gam c.ψ1 (ch k) (la k) (lam2 k) (nc.n1 k) ≤ ξ k ^ 2
  hχ : μ + ∑ k ∈ nc.K1, ξ k + (ω * sW + 1) * nc.NA ≤ χ
  hα1 : χ ^ 2 ≤ α1 ^ 2 * (1 - ∑ π, t 0 π)
  hL : 0 < Lo ∧ Dsh (∑ π, t 0 π) μ (η + n * mc) ≤ 1 ∧
    Lo ≤ (1 - ∑ π, t 0 π) * (1 - Dsh (∑ π, t 0 π) μ (η + n * mc)) ^ (a2 + 2)
  hsr : 0 ≤ sr ∧ (a2 + 2) * (a2 + 1) / 2 * (1 + Dsh (∑ π, t 0 π) μ (η + n * mc)) ^ a2 *
      ((α1 + α2 + α3) / α2 * (1 + Dsh (∑ π, t 0 π) μ 0)) *
      (((1 + η) ^ 2 * ρ0 ^ 2 * c.m1r + 4 * η * c.m1c) * (1 + μ + ∑ π, tc π)) ≤ sr * Lo
  hα3 : (n * mc * (1 + η) * (1 + μ + ∑ π, t 0 π)) ^ 2 ≤ α3 ^ 2 * (1 - ∑ π, t 0 π)
  hs0 : 1 + del 0 + (a2 + 2) * (n * (((1 + η) * c.m2c + mc) * zOf nc ω eb tc) +
        (1 + 2 * ∑ π, t ns π) * del ns) +
      (a2 + 2) * (a2 + 1) / 2 *
        (((α1 + α2 + α3) * (α1 + α3) + (α1 + α2 + α3) / α2 * (1 + Dsh (∑ π, t 0 π) μ 0) *
            (n * (((1 + η) ^ 2 * ρ0 ^ 2 * c.m2r + 4 * η * c.m2c) * zOf nc ω eb tc))) *
            (1 + Dsh (∑ π, t 0 π) μ (η + n * mc)) ^ a2 +
          ∑ i ∈ range ns, del i * (1 + ∑ π, t (i + 1) π) *
            Dsh (∑ π, t (i + 1) π) μ (η + n * mc) ^ 2 *
            (1 + Dsh (∑ π, t (i + 1) π) μ (η + n * mc)) ^ a2) ≤ s0
  hσ : (1 + mc) ^ (a2 + 2) * (1 + sr) ≤ σ
  heps : (1 + η) * ((1 + μ + 2 * ∑ π, t ns π) * del ns +
        (∑ π, t ns π) * (eb ^ ((θ ns + 1) * (θ ns + 2) / 2) / Wc ns ^ θ ns)) +
      n * ((1 + η) * (c.m1t * (1 + μ + ∑ π, tt π) + c.m2t * zOf nc ω eb tt)) ≤ eps

end Moulin.Proof.Renyi.Ad
