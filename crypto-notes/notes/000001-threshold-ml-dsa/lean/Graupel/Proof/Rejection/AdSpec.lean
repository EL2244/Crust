import Graupel.Proof.Rejection.AdDefs
import Graupel.Proof.Rejection.ChaosSpec
open Graupel.Rejection.Abstract

open MeasureTheory ProbabilityTheory Matrix Finset
open scoped ENNReal

namespace Mldsa.LawG.Ad

variable {Ξ : Type} [Fintype Ξ] {ι : Type} [Fintype ι] [DecidableEq ι]
variable {J : Type} [Fintype J] [DecidableEq J] {V : Type} {Y : Layout ι J}

def SpecLik (ι J V : Type) [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J] :
    Prop :=
  ∀ (Y : Layout ι J) (ρ : ℝ) (A : Acts Y V), ρ ^ 2 < 1 → (∀ j b, 0 < A.g j b) →
    (∀ j b, A.g j b < 1) →
    (∀ j b y x, 0 < nI ρ A j b y x) ∧ (∀ j b x, Measurable fun y => nI ρ A j b y x) ∧
    (∀ (s : St ι J V) j b x, Integrable (fun z => nI ρ A j b (accU Y s j b z).2 x) (gaussian ι) ∧
      ∫ z, nI ρ A j b (accU Y s j b z).2 x ∂(gaussian ι) = 1) ∧
    ∀ al be : J → V → (ι → ℝ) → ℝ,
      (∀ x, lik ρ A al be (init ι J V) x = 1) ∧
      (∀ d x, Measurable fun y => lik ρ A al be (d, y) x) ∧
      (∀ (s : St ι J V) j b, s.1 j = none → ∀ x,
        (∀ z, lik ρ A al be (accU Y s j b z) x =
          lik ρ A al be s x * (al j b x / A.g j b * nI ρ A j b (accU Y s j b z).2 x)) ∧
        lik ρ A al be (rejU s j b) x = lik ρ A al be s x * (be j b x / (1 - A.g j b)))

def SpecIdealA (Ξ ι J V : Type) [Fintype Ξ] [Fintype ι] [DecidableEq ι] [Fintype J]
    [DecidableEq J] : Prop :=
  ∀ (Y : Layout ι J) (S : Source Ξ ι) (ρ Smax gb : ℝ) (A : Acts Y V), 0 < ρ → ρ < 1 →
    (∀ j b, 0 < A.g j b) → (∀ j b, A.g j b < 1) →
    (∀ s, Dens S ρ A (aI ρ A) (bI ρ Smax gb A) s = PP ρ Smax gb A (S.F ρ) s) ∧
    (∀ s, Rp S ρ A.sim s = QQ Y (S.F ρ) s) ∧ (∀ s, 0 < Rp S ρ A.sim s) ∧
    (∀ (s : St ι J V) j Φ, s.1 j = none → Tame Φ → Reads (Y.I j) Φ →
      S.Ex (fun x => lik ρ A (aI ρ A) (bI ρ Smax gb A) s x * smooth ρ Φ x) =
        mg (Unt Y s.1) (fun z => Φ z * TP ρ Smax gb A s.1 (S.F ρ) z) s.2) ∧
    (∀ j b x, aI ρ A j b x + bI ρ Smax gb A j b x = 1 + gb * smooth ρ (psi1 Smax (A.vt ρ j b)) x) ∧
    (∀ j b x, max (Real.exp (A.S ρ j b x) - Real.exp Smax) 0 ≤ smooth ρ (psi1 Smax (A.vt ρ j b)) x)

structure StepC where
  (β gam ω1 ψ1 μ1 m1c m2c m1r m2r m1t m2t : ℝ)

structure Base (ρ Smax gb : ℝ) (A : Acts Y V) : Prop where
  ρ_pos : 0 < ρ
  ρ_lt : ρ < 1
  g_pos : ∀ j b, 0 < A.g j b
  g_le : ∀ j b, A.g j b ≤ gb
  gb_lt : gb < 1
  c_le : ∀ j b, A.g j b * Real.exp Smax ≤ 1

def SpecPot (ι J V : Type) [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J] : Prop :=
  ∀ (Y : Layout ι J) (A : Acts Y V), (∀ j b, 0 ≤ A.g j b) → (∀ j b, A.g j b ≤ 1) →
    (∀ c : ℝ, Sup A fun _ => c) ∧
    (∀ σ f f', SupG A σ f → SupG A σ f' → SupG A σ fun s => f s + f' s) ∧
    (∀ σ f (c : ℝ), 0 ≤ c → SupG A σ f → SupG A σ fun s => c * f s) ∧
    (∀ σ f, 0 < σ → SupG A σ f → (∀ s, 0 ≤ f s) → Sup A fun s => σ ^ nfree s.1 * f s) ∧
    (∀ σ f, 0 ≤ σ → Sup A f → SupG A σ fun s => σ ^ nused s.1 * f s) ∧
    (∀ c : ℝ, 0 ≤ c → Pot A (fun _ => c) c) ∧
    (∀ f f' c c', Pot A f c → Pot A f' c' → Pot A (fun s => f s + f' s) (c + c')) ∧
    (∀ f c (k : ℝ), 0 ≤ k → Pot A f c → Pot A (fun s => k * f s) (k * c)) ∧
    (∀ f f' c c', (∀ s, f s ≤ f' s) → c' ≤ c → Pot A f' c' → Pot A f c) ∧
    (∀ {P : Type} (T : Finset P) (f : P → St ι J V → ℝ) (c : P → ℝ), (∀ π ∈ T, Pot A (f π) (c π)) →
      Pot A (fun s => ∑ π ∈ T, f π s) (∑ π ∈ T, c π)) ∧
    (∀ X Λ : St ι J V → ℝ, (∀ d, Measurable fun y => X (d, y)) →
      (∀ s j b, s.1 j = none → Integrable (fun z => X (accU Y s j b z)) (gaussian ι)) → Sup A Λ →
      (∀ s, 0 ≤ Λ s) → (∀ s j b, s.1 j = none → Estep A X s j b ≤ X s + Λ s) →
      Sup A fun s => X s + nfree s.1 * Λ s) ∧
    nfree (init ι J V).1 = Fintype.card J ∧ nused (init ι J V).1 = 0 ∧
    (∀ d : Dst J V, nfree d + nused d = Fintype.card J)

def SpecTame (Ξ ι J V : Type) [Fintype Ξ] [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J] :
    Prop :=
  (∀ p : MP ι, Tame (wick p)) ∧
  (∀ (d : ℕ → ℝ) (U : Matrix ι ι ℝ) (r K : ℕ), Uᵀ * U = 1 → Tame (FrK d U r K)) ∧
  (∀ (S : Source Ξ ι) (ρ : ℝ), 0 ≤ ρ → ρ < 1 → Tame (S.F ρ)) ∧
  ∀ (Y : Layout ι J) (ρ Smax gb : ℝ) (A : Acts Y V), Base ρ Smax gb A →
    (∀ s, PP ρ Smax gb A (fun _ => 1) s = EWd ρ Smax gb A s.1) ∧ (∀ s : St ι J V, QQ Y (fun _ => 1) s = (1 : ℝ)) ∧
    (∀ {P : Type} (T : Finset P) (G : P → (ι → ℝ) → ℝ), (∀ π ∈ T, Tame (G π)) → ∀ s : St ι J V,
      PP ρ Smax gb A (fun y => 1 + ∑ π ∈ T, G π y) s =
        EWd ρ Smax gb A s.1 + ∑ π ∈ T, PP ρ Smax gb A (G π) s ∧
      QQ Y (fun y => 1 + ∑ π ∈ T, G π y) s = 1 + ∑ π ∈ T, QQ Y (G π) s) ∧
    (∀ G, Tame G → ∀ d, (Measurable fun y => PP ρ Smax gb A G (d, y)) ∧
      (Measurable fun y => QQ (V := V) Y G (d, y))) ∧
    (∀ d, Measurable fun y => ell ρ A (d, y)) ∧
    ∀ μ1 : ℝ, 0 ≤ μ1 → (∀ j b, ∫ y, W1 ρ Smax gb A j b y ∂(gaussian ι) ≤ 1 + μ1) →
      ∀ d, 1 ≤ EWd ρ Smax gb A d ∧ EWd ρ Smax gb A d ≤ (1 + μ1) ^ Fintype.card J

noncomputable def xiSq (n H k : ℕ) (β gb gam ψ1 ch la lam2 nk : ℝ) : ℝ :=
  (1 + la) ^ n * lam2 ^ n * n *
    (β * ch ^ 2 * (gb + (1 + 1 / la) * (17 / 16) * gam * (β * k) / 4) * (k / H) +
      (1 + 1 / la) * 17 * ψ1 ^ 2) * nk ^ 2

structure NormC (P : Type) where
  q : P → ℕ
  N : P → ℝ
  K1 : Finset ℕ
  n1 : ℕ → ℝ
  NA : ℝ

def NormOK {P : Type} [Fintype P] (F : (ι → ℝ) → ℝ) (d : ℕ → ℝ) (U : Matrix ι ι ℝ) (c : NormC P) :
    Prop :=
  (∃ G : P → (ι → ℝ) → ℝ, (∀ π, Tame (G π)) ∧ (∀ y, F y = 1 + ∑ π, G π y) ∧
    ∀ π, ∫ y, G π y ^ (2 * c.q π) ∂(gaussian ι) ≤ c.N π ^ (2 * c.q π)) ∧
  (∀ k ∈ c.K1, ∫ y, FrK d U 1 k y ^ 2 ∂(gaussian ι) ≤ c.n1 k ^ 2) ∧
  ∫ y, (F y - 1 - ∑ k ∈ c.K1, FrK d U 1 k y) ^ 2 ∂(gaussian ι) ≤ c.NA ^ 2

noncomputable def zOf {P : Type} [Fintype P] (c : NormC P) (ω eb : ℝ) (t : P → ℝ) : ℝ :=
  ∑ π, (ω * c.N π) ^ c.q π * ((1 + eb) / 2) / t π ^ (c.q π - 1)

def Good (ρ cap : ℝ) (A : Acts Y V) (d : Dst J V) (x : ι → ℝ) : Prop :=
  ∀ j b acc, d j = some (b, acc) → |A.S ρ j b x| ≤ cap

end Mldsa.LawG.Ad
