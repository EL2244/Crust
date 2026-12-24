import Moulin.Proof.Outcomes.Lab
import Moulin.Proof.Renyi.AdSpec2
import Moulin.Proof.Renyi.AdXZ

open MeasureTheory ProbabilityTheory Matrix Finset
open scoped ENNReal

namespace Moulin.Proof.Outcomes
open Moulin.Proof.Renyi Moulin.Proof.Renyi.Ad

open Classical in
def SpecBlockR (Ξ ι J W : Type) [Fintype Ξ] [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J] :
    Prop :=
  ∀ (Y : Layout ι J) (S : Src Ξ ι) (ρ bb Smax cap gb cb ρ0 s0 σ eps : ℝ) (d : ℕ → ℝ)
    (U : Matrix ι ι ℝ) (A : Acts Y W) (c : StepC) (P : Type) [Fintype P] (nc : NormC P) (n a2 : ℕ),
    0 < ρ → ρ < 1 → Flat U → 0 ≤ ρ0 → Fintype.card J ≤ n → Gate ρ bb Smax cap gb cb ρ0 A →
    StepOK ρ Smax cap gb ρ0 A c → NormOK (S.F ρ) d U nc →
    ∀ hC : Close2 n (Fintype.card ι) a2 gb cb ρ0 c nc s0 σ eps,
    ∃ (C : St ι J W → Prop) (Ψ : St ι J W → ℝ) (e1 : ℝ),
      (∀ dd, MeasurableSet {y | C (dd, y)}) ∧ (∀ s, 0 ≤ Ψ s) ∧
      (∀ s, C s → RR S ρ Smax cap gb ρ0 A s ^ (a2 + 2) / Rp S ρ A.sim s ^ (a2 + 2 - 1) ≤ Ψ s) ∧
      SupG A σ Ψ ∧ Ψ (init ι J W) ≤ s0 ∧
      Pot A (fun s => if C s then 0 else RR S ρ Smax cap gb ρ0 A s) e1 ∧
      e1 + n * ((1 + hC.η) * (c.m1t * (1 + hC.μ + ∑ π, hC.tt π) + c.m2t * zOf nc hC.ω hC.eb hC.tt)) ≤
        eps

def SpecCapD (Ξ ι J V D : Type) [Fintype Ξ] [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
    [Fintype D] : Prop :=
  ∀ (Y : Layout ι J) (S : Src Ξ ι) (ρ bb Smax cap gb cb ρ0 η1 η μ ω eb mc : ℝ) (A : ActsD Y V D)
    (c : StepC) (P : Type) [Fintype P] (nc : NormC P) (G : P → (ι → ℝ) → ℝ) (tc tt : P → ℝ),
    GateD ρ bb Smax cap gb cb ρ0 A → cb * (1 + ρ0) ≤ 1 →
    XL.Ctx S ρ bb Smax cap gb cb ρ0 η1 η μ ω eb mc (A.lab ρ Smax cap) c P nc G tc tt →
    (∀ dd, Measurable fun y => RgL S ρ Smax cap A (dd, y)) ∧
    (∀ dd, Measurable fun y => RpL S ρ Smax cap A (dd, y)) ∧
    (∀ s, 0 ≤ RgL S ρ Smax cap A s ∧ RgL S ρ Smax cap A s ≤ RR S ρ Smax cap gb ρ0 (A.lab ρ Smax cap) s ∧
      RgL S ρ Smax cap A s ≤ RpL S ρ Smax cap A s) ∧
    ∃ Λ : St ι J (V × D) → ℝ, SupGD ρ Smax cap A 1 Λ ∧ (∀ s, 0 ≤ Λ s) ∧
      (∀ s, RpL S ρ Smax cap A s - RgL S ρ Smax cap A s ≤ Λ s) ∧
      Λ (init ι J (V × D)) ≤
        Fintype.card J * ((1 + η) * (c.m1t * (1 + μ + ∑ π, tt π) + c.m2t * zOf nc ω eb tt))

end Moulin.Proof.Outcomes
