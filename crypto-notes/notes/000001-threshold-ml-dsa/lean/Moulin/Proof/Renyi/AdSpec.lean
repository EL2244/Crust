import Moulin.Model.Renyi.Adaptive
import Moulin.Proof.Renyi.ChaosSpec

open MeasureTheory ProbabilityTheory Matrix Finset
open scoped ENNReal

namespace Moulin.Proof.Renyi.Ad

variable {Ξ : Type} [Fintype Ξ] {ι : Type} [Fintype ι] [DecidableEq ι]
variable {J : Type} [Fintype J] [DecidableEq J] {V : Type} {Y : Layout ι J}

def SpecLik (ι J V : Type) [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J] :
    Prop :=
  ∀ (Y : Layout ι J) (ρ : ℝ) (A : Acts Y V), ρ ^ 2 < 1 → (∀ j b, 0 < A.g j b) →
    (∀ j b, A.g j b < 1) →
    (∀ j b y x, 0 < nI ρ A j b y x) ∧ (∀ j b x, Measurable fun y => nI ρ A j b y x) ∧
    (∀ (s : St ι J V) j b x, Integrable (fun z => nI ρ A j b (accU Y s j b z).2 x) (γ ι) ∧
      ∫ z, nI ρ A j b (accU Y s j b z).2 x ∂(γ ι) = 1) ∧
    ∀ al be : J → V → (ι → ℝ) → ℝ,
      (∀ x, lik ρ A al be (init ι J V) x = 1) ∧
      (∀ d x, Measurable fun y => lik ρ A al be (d, y) x) ∧
      (∀ (s : St ι J V) j b, s.1 j = none → ∀ x,
        (∀ z, lik ρ A al be (accU Y s j b z) x =
          lik ρ A al be s x * (al j b x / A.g j b * nI ρ A j b (accU Y s j b z).2 x)) ∧
        lik ρ A al be (rejU s j b) x = lik ρ A al be s x * (be j b x / (1 - A.g j b)))

def SpecIdealA (Ξ ι J V : Type) [Fintype Ξ] [Fintype ι] [DecidableEq ι] [Fintype J]
    [DecidableEq J] : Prop :=
  ∀ (Y : Layout ι J) (S : Src Ξ ι) (ρ Smax gb : ℝ) (A : Acts Y V), 0 < ρ → ρ < 1 →
    (∀ j b, 0 < A.g j b) → (∀ j b, A.g j b < 1) →
    (∀ s, Dens S ρ A (aI ρ A) (bI ρ Smax gb A) s = PP ρ Smax gb A (S.F ρ) s) ∧
    (∀ s, Rp S ρ A.sim s = QQ Y (S.F ρ) s) ∧ (∀ s, 0 < Rp S ρ A.sim s) ∧
    (∀ (s : St ι J V) j Φ, s.1 j = none → Tame Φ → Dep (Y.I j) Φ →
      S.Ex (fun x => lik ρ A (aI ρ A) (bI ρ Smax gb A) s x * sm ρ Φ x) =
        mg (Unt Y s.1) (fun z => Φ z * TP ρ Smax gb A s.1 (S.F ρ) z) s.2) ∧
    (∀ j b x, aI ρ A j b x + bI ρ Smax gb A j b x = 1 + gb * sm ρ (psi1 Smax (A.vt ρ j b)) x) ∧
    (∀ j b x, max (Real.exp (A.S ρ j b x) - Real.exp Smax) 0 ≤ sm ρ (psi1 Smax (A.vt ρ j b)) x)

structure StepC where
  (β gam ω1 ψ1 μ1 m1c m2c m1r m2r m1t m2t : ℝ)

structure StepOK (ρ Smax cap gb ρ0 : ℝ) (A : Acts Y V) (c : StepC) : Prop where
  vt_le : ∀ j b, sq (A.vt ρ j b) ≤ c.β
  gam_le : ∀ j b, A.g j b / (1 - A.g j b) ≤ c.gam
  one_le : 1 ≤ c.ω1
  W_l2 : ∀ j b, ∫ y, W1 ρ Smax gb A j b y ^ 2 ∂(γ ι) ≤ c.ω1 ^ 2
  ψ_nonneg : 0 ≤ c.ψ1
  ψ_l2 : ∀ j b, ∫ y, (gb * psi1 Smax (A.vt ρ j b) y / (1 - A.g j b)) ^ 2 ∂(γ ι) ≤ c.ψ1 ^ 2
  W_mean : ∀ j b, ∫ y, W1 ρ Smax gb A j b y ∂(γ ι) ≤ 1 + c.μ1
  clip : ∀ j b, ∃ Φ, Test Y j Φ c.m1c c.m2c ∧ ∀ x, gb * sm ρ (psi1 Smax (A.vt ρ j b)) x +
    (if Smax < A.S ρ j b x then ρ0 * (aI ρ A j b x + A.g j b * Real.exp Smax) else 0) ≤ sm ρ Φ x
  rho : ∀ j b, ∃ Φ, Test Y j Φ c.m1r c.m2r ∧ ∀ x, aI ρ A j b x +
    min (aI ρ A j b x) (A.g j b * Real.exp Smax) ^ 2 /
      (1 - min (aI ρ A j b x) (A.g j b * Real.exp Smax)) ≤ sm ρ Φ x
  cap : ∀ j b, ∃ Φ, Test Y j Φ c.m1t c.m2t ∧
    ∀ x, (if cap < |A.S ρ j b x| then (1 : ℝ) else 0) ≤ sm ρ Φ x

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
      (∀ s j b, s.1 j = none → Integrable (fun z => X (accU Y s j b z)) (γ ι)) → Sup A Λ →
      (∀ s, 0 ≤ Λ s) → (∀ s j b, s.1 j = none → Estep A X s j b ≤ X s + Λ s) →
      Sup A fun s => X s + nfree s.1 * Λ s) ∧
    nfree (init ι J V).1 = Fintype.card J ∧ nused (init ι J V).1 = 0 ∧
    (∀ d : Dst J V, nfree d + nused d = Fintype.card J)

def SpecTame (Ξ ι J V : Type) [Fintype Ξ] [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J] :
    Prop :=
  (∀ p : MP ι, Tame (wick p)) ∧
  (∀ (d : ℕ → ℝ) (U : Matrix ι ι ℝ) (r K : ℕ), Uᵀ * U = 1 → Tame (FrK d U r K)) ∧
  (∀ (S : Src Ξ ι) (ρ : ℝ), 0 ≤ ρ → ρ < 1 → Tame (S.F ρ)) ∧
  ∀ (Y : Layout ι J) (ρ Smax gb : ℝ) (A : Acts Y V), Base ρ Smax gb A →
    (∀ s, PP ρ Smax gb A (fun _ => 1) s = EWd ρ Smax gb A s.1) ∧ (∀ s : St ι J V, QQ Y (fun _ => 1) s = (1 : ℝ)) ∧
    (∀ {P : Type} (T : Finset P) (G : P → (ι → ℝ) → ℝ), (∀ π ∈ T, Tame (G π)) → ∀ s : St ι J V,
      PP ρ Smax gb A (fun y => 1 + ∑ π ∈ T, G π y) s =
        EWd ρ Smax gb A s.1 + ∑ π ∈ T, PP ρ Smax gb A (G π) s ∧
      QQ Y (fun y => 1 + ∑ π ∈ T, G π y) s = 1 + ∑ π ∈ T, QQ Y (G π) s) ∧
    (∀ G, Tame G → ∀ d, (Measurable fun y => PP ρ Smax gb A G (d, y)) ∧
      (Measurable fun y => QQ (V := V) Y G (d, y))) ∧
    (∀ d, Measurable fun y => ell ρ A (d, y)) ∧
    ∀ μ1 : ℝ, 0 ≤ μ1 → (∀ j b, ∫ y, W1 ρ Smax gb A j b y ∂(γ ι) ≤ 1 + μ1) →
      ∀ d, 1 ≤ EWd ρ Smax gb A d ∧ EWd ρ Smax gb A d ≤ (1 + μ1) ^ Fintype.card J

def SpecPrim (ι J V : Type) [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J] : Prop :=
  ∀ (Y : Layout ι J) (ρ Smax gb β ω1 : ℝ) (A : Acts Y V), Base ρ Smax gb A →
    (∀ j b, sq (A.vt ρ j b) ≤ β) → 1 ≤ ω1 →
    (∀ j b, ∫ y, W1 ρ Smax gb A j b y ^ 2 ∂(γ ι) ≤ ω1 ^ 2) →
    (∀ θ : ℕ, SupG A (Real.exp (θ * (θ + 1) * β / 2)) fun s => (ell ρ A s)⁻¹ ^ θ) ∧
    ell ρ A (init ι J V) = 1 ∧
    ∀ (G : (ι → ℝ) → ℝ) (q : ℕ), Tame G → 1 ≤ q →
      SupG A (ω1 ^ (2 * q)) (fun s => ell ρ A s * NP ρ Smax gb A q G s) ∧
      Sup A (NQ Y q G) ∧
      NP ρ Smax gb A q G (init ι J V) = ∫ y, G y ^ (2 * q) ∂(γ ι) ∧
      NQ Y q G (init ι J V) = ∫ y, G y ^ (2 * q) ∂(γ ι) ∧
      (∀ s, 0 ≤ NP ρ Smax gb A q G s ∧ 0 ≤ NQ Y q G s ∧
        PP ρ Smax gb A G s ^ (2 * q) ≤ NP ρ Smax gb A q G s ∧ QQ Y G s ^ (2 * q) ≤ NQ Y q G s) ∧
      ∀ (s : St ι J V) j Φ (m1 m2 t : ℝ), s.1 j = none → Test Y j Φ m1 m2 → 0 < t →
        mg (Unt Y s.1) (fun z => Φ z * TP ρ Smax gb A s.1 G z) s.2 ≤
          t * m1 + m2 * √(NP ρ Smax gb A q G s) / t ^ (q - 1)

def SpecPair (ι J V : Type) [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J] : Prop :=
  ∀ (Y : Layout ι J) (ρ Smax gb : ℝ) (A : Acts Y V), Base ρ Smax gb A →
    ∀ {P : Type} (T : Finset P) (G : P → (ι → ℝ) → ℝ), (∀ π ∈ T, Tame (G π)) →
    ∀ (s : St ι J V) j Φ, s.1 j = none → Tame Φ → Dep (Y.I j) Φ →
      mg (Unt Y s.1) (fun z => Φ z * TP ρ Smax gb A s.1 (fun y => 1 + ∑ π ∈ T, G π y) z) s.2 =
        EWd ρ Smax gb A s.1 * ∫ y, Φ y ∂(γ ι) +
          ∑ π ∈ T, mg (Unt Y s.1) (fun z => Φ z * TP ρ Smax gb A s.1 (G π) z) s.2

noncomputable def xiSq (n H k : ℕ) (β gb gam ψ1 ch la lam2 nk : ℝ) : ℝ :=
  (1 + la) ^ n * lam2 ^ n * n *
    (β * ch ^ 2 * (gb + (1 + 1 / la) * (17 / 16) * gam * (β * k) / 4) * (k / H) +
      (1 + 1 / la) * 17 * ψ1 ^ 2) * nk ^ 2

def SpecXi (ι J V : Type) [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J] : Prop :=
  ∀ (Y : Layout ι J) (ρ Smax gb β gam ω1 ψ1 ch la lam2 nk : ℝ) (A : Acts Y V) (d : ℕ → ℝ)
    (U : Matrix ι ι ℝ) (k : ℕ), Base ρ Smax gb A → Flat U → (∀ j b, sq (A.vt ρ j b) ≤ β) →
    (∀ j b, A.g j b / (1 - A.g j b) ≤ gam) → 0 ≤ β → 0 ≤ gam → 0 ≤ gb → 1 ≤ ω1 →
    (∀ j b, ∫ y, W1 ρ Smax gb A j b y ^ 2 ∂(γ ι) ≤ ω1 ^ 2) → 0 ≤ ψ1 →
    (∀ j b, ∫ y, (gb * psi1 Smax (A.vt ρ j b) y / (1 - A.g j b)) ^ 2 ∂(γ ι) ≤ ψ1 ^ 2) →
    Real.cosh √(β * k) ≤ ch → 0 < la → ω1 ^ 2 ≤ lam2 →
    gb * (2 * ch ^ 2 - 1) + (1 - gb) * ω1 ^ 2 ≤ lam2 →
    ∫ y, FrK d U 1 k y ^ 2 ∂(γ ι) ≤ nk ^ 2 →
    Pot A (fun s => (PP ρ Smax gb A (FrK d U 1 k) s - QQ Y (FrK d U 1 k) s) ^ 2)
      (xiSq (Fintype.card J) (Fintype.card ι) k β gb gam ψ1 ch la lam2 nk)

structure NormC (P : Type) where
  q : P → ℕ
  N : P → ℝ
  K1 : Finset ℕ
  n1 : ℕ → ℝ
  NA : ℝ

def NormOK {P : Type} [Fintype P] (F : (ι → ℝ) → ℝ) (d : ℕ → ℝ) (U : Matrix ι ι ℝ) (c : NormC P) :
    Prop :=
  (∃ G : P → (ι → ℝ) → ℝ, (∀ π, Tame (G π)) ∧ (∀ y, F y = 1 + ∑ π, G π y) ∧
    ∀ π, ∫ y, G π y ^ (2 * c.q π) ∂(γ ι) ≤ c.N π ^ (2 * c.q π)) ∧
  (∀ k ∈ c.K1, ∫ y, FrK d U 1 k y ^ 2 ∂(γ ι) ≤ c.n1 k ^ 2) ∧
  ∫ y, (F y - 1 - ∑ k ∈ c.K1, FrK d U 1 k y) ^ 2 ∂(γ ι) ≤ c.NA ^ 2

noncomputable def zOf {P : Type} [Fintype P] (c : NormC P) (ω eb : ℝ) (t : P → ℝ) : ℝ :=
  ∑ π, (ω * c.N π) ^ c.q π * ((1 + eb) / 2) / t π ^ (c.q π - 1)

noncomputable def Zt {P : Type} [Fintype P] (ρ Smax gb : ℝ) (A : Acts Y V) (q : P → ℕ)
    (G : P → (ι → ℝ) → ℝ) (t : P → ℝ) (s : St ι J V) : ℝ :=
  ∑ π, √(NP ρ Smax gb A (q π) (G π) s) / t π ^ (q π - 1)

noncomputable def eA (ρ Smax cap ρ0 : ℝ) (A : Acts Y V) (j : J) (b : V) (x : ι → ℝ) : ℝ :=
  if |A.S ρ j b x| ≤ cap then
    (if A.S ρ j b x ≤ Smax then A.p j b x - aI ρ A j b x else ρ0 * aI ρ A j b x) else 0
noncomputable def eR (ρ Smax cap ρ0 : ℝ) (A : Acts Y V) (j : J) (b : V) (x : ι → ℝ) : ℝ :=
  if |A.S ρ j b x| ≤ cap then
    (if A.S ρ j b x ≤ Smax then aI ρ A j b x - A.p j b x else ρ0 * (A.g j b * Real.exp Smax)) else 0
noncomputable def RR (S : Src Ξ ι) (ρ Smax cap gb ρ0 : ℝ) (A : Acts Y V) :
    St ι J V → ℝ :=
  Dens S ρ A (fun j b x => aI ρ A j b x + eA ρ Smax cap ρ0 A j b x)
    fun j b x => bI ρ Smax gb A j b x + eR ρ Smax cap ρ0 A j b x

def Good (ρ cap : ℝ) (A : Acts Y V) (d : Dst J V) (x : ι → ℝ) : Prop :=
  ∀ j b acc, d j = some (b, acc) → |A.S ρ j b x| ≤ cap

open Classical in
noncomputable def Rg (S : Src Ξ ι) (ρ cap : ℝ) (A : Acts Y V) (s : St ι J V) : ℝ :=
  S.Ex fun x => if Good ρ cap A s.1 x then lik ρ A A.p (fun j b x => 1 - A.p j b x) s x else 0

def SpecX (Ξ ι J V : Type) [Fintype Ξ] [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J] :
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
    let Pf := PP ρ Smax gb A (S.F ρ)
    let R := RR S ρ Smax cap gb ρ0 A
    (∀ s, 0 < Pf s) ∧ (∀ s, (1 - η) * Pf s ≤ R s ∧ R s ≤ (1 + η) * Pf s) ∧
    (∀ d, Measurable fun y => Rg S ρ cap A (d, y)) ∧ (∀ d, Measurable fun y => R (d, y)) ∧
    (∀ s, 0 ≤ Rg S ρ cap A s ∧ Rg S ρ cap A s ≤ R s ∧ Rg S ρ cap A s ≤ Rp S ρ A s) ∧
    Sup A (Rp S ρ A.sim) ∧ Sup A (fun s => -Rp S ρ A.sim s) ∧ Rp S ρ A.sim (init ι J V) = 1 ∧
    Pot A (fun s => R s / (1 + mc) ^ nused s.1)
      (1 + Fintype.card J * (((1 + η) * c.m2c + mc) * zOf nc ω eb tc)) ∧
    Pot A (fun s => (R s - Pf s) ^ 2 / Pf s)
      (Fintype.card J * (((1 + η) ^ 2 * ρ0 ^ 2 * c.m1r + 4 * η * c.m1c) * (1 + μ + ∑ π, tc π) +
        ((1 + η) ^ 2 * ρ0 ^ 2 * c.m2r + 4 * η * c.m2c) * zOf nc ω eb tc)) ∧
    Pot A (fun s => Rp S ρ A s - Rg S ρ cap A s)
      (Fintype.card J * ((1 + η) * (c.m1t * (1 + μ + ∑ π, tt π) + c.m2t * zOf nc ω eb tt)))

end Moulin.Proof.Renyi.Ad
