import Graupel.Proof.Rejection.AdSpec
import Graupel.Proof.Rejection.AsmSpec
import Graupel.Proof.Rejection.LDefs
open Graupel.Rejection.Abstract

open MeasureTheory ProbabilityTheory Matrix Finset
open scoped ENNReal

namespace Mldsa.LawG.Lb
open Graupel.Rejection.Abstract (Layout Move)
open Mldsa.LawG.Ad (Acts St Dst init accU rejU nfree nused Estep Tame Test Unt RejC QQ NQ ell aI nI StepC NormC NormOK zOf xiSq psi1)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {J : Type} [Fintype J] [DecidableEq J]
variable {V Λ : Type} [Fintype Λ] {Ξ : Type} [Fintype Ξ] {Y : Layout ι J}

def SpecInter (Ξ ι J V Λ : Type) [Fintype Ξ] [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
    [Countable V] [Fintype Λ] : Prop :=
  ∀ (Y : Layout ι J) (S : Source Ξ ι) (ρ : ℝ) (A : Tests Y V Λ Ξ) (a : ℕ) (s0 σ eps : ℝ),
    ρ ^ 2 < 1 → (∀ j b l, 0 < A.g j b l) → (∀ j b l, A.g j b l < 1) → (∀ j b l, 0 < A.P0 j b l) →
    (∀ j b, ∑ l, A.P0 j b l = 1) → (∀ j b l ξ, 0 ≤ A.pa j b l ξ) → (∀ j b l ξ, 0 ≤ A.pr j b l ξ) →
    (∀ j b ξ, ∑ l, (A.pa j b l ξ + A.pr j b l ξ) = 1) → 2 ≤ a → 1 ≤ s0 → 1 ≤ σ → 0 ≤ eps →
    BlockPot S ρ A a s0 σ eps → Concl S ρ A a s0 σ eps

def SpecPot (Ξ ι J V Λ : Type) [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J] [Fintype Λ] :
    Prop :=
  ∀ (Y : Layout ι J) (A : Tests Y V Λ Ξ), (∀ j b l, 0 ≤ A.g j b l) → (∀ j b l, A.g j b l ≤ 1) →
    (∀ j b l, 0 ≤ A.P0 j b l) → (∀ j b, ∑ l, A.P0 j b l = 1) →
    (∀ σ f, Ad.SupG A.act σ f → SupG A σ f) ∧ (∀ f c, Ad.Pot A.act f c → Pot A f c) ∧
    (∀ σ f f', SupG A σ f → SupG A σ f' → SupG A σ fun s => f s + f' s) ∧
    (∀ σ f (c : ℝ), 0 ≤ c → SupG A σ f → SupG A σ fun s => c * f s) ∧
    (∀ σ f, 0 ≤ σ → Sup A f → SupG A σ fun s => σ ^ nused s.1 * f s) ∧
    (∀ c : ℝ, 0 ≤ c → Pot A (fun _ => c) c) ∧
    (∀ f f' c c', Pot A f c → Pot A f' c' → Pot A (fun s => f s + f' s) (c + c')) ∧
    (∀ f c (k : ℝ), 0 ≤ k → Pot A f c → Pot A (fun s => k * f s) (k * c)) ∧
    (∀ f f' c c', (∀ s, f s ≤ f' s) → c' ≤ c → Pot A f' c' → Pot A f c) ∧
    (∀ X Λ' : St ι J (V × Λ) → ℝ, (∀ d, Measurable fun y => X (d, y)) →
      (∀ s j b, s.1 j = none → Integrable (fun z => X (accU Y s j b z)) (gaussian ι)) → Sup A Λ' →
      (∀ s, 0 ≤ Λ' s) → (∀ s j b, s.1 j = none → EstepL A X s j b ≤ X s + Λ' s) →
      Sup A fun s => X s + nfree s.1 * Λ' s)

def SpecLin (ι J U : Type) [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J] : Prop :=
  ∀ (Y : Layout ι J) (ρ : ℝ) (B : Acts Y U) (W : J → U → (ι → ℝ) → ℝ), Fam ρ B W →
    (∀ {P : Type} (T : Finset P) (G : P → (ι → ℝ) → ℝ), (∀ π ∈ T, Tame (G π)) → ∀ s : St ι J U,
      PP ρ B W (fun y => 1 + ∑ π ∈ T, G π y) s = EWd W s.1 + ∑ π ∈ T, PP ρ B W (G π) s ∧
      ∀ j Φ, s.1 j = none → Tame Φ → Reads (Y.I j) Φ →
        mg (Unt Y s.1) (fun z => Φ z * TP ρ B W s.1 (fun y => 1 + ∑ π ∈ T, G π y) z) s.2 =
          EWd W s.1 * ∫ y, Φ y ∂(gaussian ι) +
            ∑ π ∈ T, mg (Unt Y s.1) (fun z => Φ z * TP ρ B W s.1 (G π) z) s.2) ∧
    (∀ G, Tame G → ∀ d, Measurable fun y => PP ρ B W G (d, y)) ∧
    EWd W (init ι J U).1 = 1 ∧
    (∀ (s : St ι J U) j b, s.1 j = none → (∀ z, EWd W (accU Y s j b z).1 = EWd W s.1) ∧
      EWd W (rejU s j b).1 = EWd W s.1 * ∫ y, W j b y ∂(gaussian ι)) ∧
    ∀ μ1 : ℝ, 0 ≤ μ1 → (∀ j b, |∫ y, W j b y ∂(gaussian ι) - 1| ≤ μ1) →
      ∀ d, |EWd W d - 1| ≤ (1 + μ1) ^ Fintype.card J - 1

def SpecPrim (ι J U : Type) [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J] : Prop :=
  ∀ (Y : Layout ι J) (ρ β ω1 : ℝ) (B : Acts Y U) (W : J → U → (ι → ℝ) → ℝ), Fam ρ B W →
    (∀ j b, normSq (B.vt ρ j b) ≤ β) → 1 ≤ ω1 → (∀ j b, ∫ y, W j b y ^ 2 ∂(gaussian ι) ≤ ω1 ^ 2) →
    (∀ θ : ℕ, Ad.SupG B (Real.exp (θ * (θ + 1) * β / 2)) fun s => (ell ρ B s)⁻¹ ^ θ) ∧
    ell ρ B (init ι J U) = 1 ∧
    ∀ (G : (ι → ℝ) → ℝ) (q : ℕ), Tame G → 1 ≤ q →
      Ad.SupG B (ω1 ^ (2 * q)) (fun s => ell ρ B s * NP ρ B W q G s) ∧
      Ad.Sup B (NQ Y q G) ∧
      NP ρ B W q G (init ι J U) = ∫ y, G y ^ (2 * q) ∂(gaussian ι) ∧
      NQ Y q G (init ι J U) = ∫ y, G y ^ (2 * q) ∂(gaussian ι) ∧
      (∀ s, 0 ≤ NP ρ B W q G s ∧ 0 ≤ NQ Y q G s ∧
        PP ρ B W G s ^ (2 * q) ≤ NP ρ B W q G s ∧ QQ Y G s ^ (2 * q) ≤ NQ Y q G s) ∧
      ∀ (s : St ι J U) j Φ (m1 m2 t : ℝ), s.1 j = none → Test Y j Φ m1 m2 → 0 < t →
        mg (Unt Y s.1) (fun z => Φ z * TP ρ B W s.1 G z) s.2 ≤
          t * m1 + m2 * √(NP ρ B W q G s) / t ^ (q - 1)

def SpecIdeal (Ξ ι J U : Type) [Fintype Ξ] [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J] :
    Prop :=
  ∀ (Y : Layout ι J) (S : Source Ξ ι) (ρ : ℝ) (B : Acts Y U) (W : J → U → (ι → ℝ) → ℝ), Fam ρ B W →
    (∀ s, Ad.Dens S ρ B (aI ρ B) (bW ρ B W) s = PP ρ B W (S.F ρ) s) ∧
    ∀ (s : St ι J U) j Φ, s.1 j = none → Tame Φ → Reads (Y.I j) Φ →
      S.Ex (fun x => Ad.lik ρ B (aI ρ B) (bW ρ B W) s x * smooth ρ Φ x) =
        mg (Unt Y s.1) (fun z => Φ z * TP ρ B W s.1 (S.F ρ) z) s.2

def SpecXi (ι J U : Type) [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J] : Prop :=
  ∀ (Y : Layout ι J) (ρ gb β gam ω1 ψ1 ch la lam2 nk : ℝ) (B : Acts Y U)
    (W : J → U → (ι → ℝ) → ℝ) (d : ℕ → ℝ) (Um : Matrix ι ι ℝ) (k : ℕ), Fam ρ B W → Flat Um →
    (∀ j b, B.g j b ≤ gb) → (∀ j b, normSq (B.vt ρ j b) ≤ β) →
    (∀ j b, B.g j b / (1 - B.g j b) ≤ gam) → 0 ≤ β → 0 ≤ gam → 0 ≤ gb → 1 ≤ ω1 →
    (∀ j b, ∫ y, W j b y ^ 2 ∂(gaussian ι) ≤ ω1 ^ 2) → 0 ≤ ψ1 →
    (∀ j b, ∫ y, (W j b y - W0 ρ B j b y) ^ 2 ∂(gaussian ι) ≤ ψ1 ^ 2) →
    Real.cosh √(β * k) ≤ ch → 0 < la → ω1 ^ 2 ≤ lam2 →
    gb * (2 * ch ^ 2 - 1) + (1 - gb) * ω1 ^ 2 ≤ lam2 →
    ∫ y, FrK d Um 1 k y ^ 2 ∂(gaussian ι) ≤ nk ^ 2 →
    Ad.Pot B (fun s => (PP ρ B W (FrK d Um 1 k) s - QQ Y (FrK d Um 1 k) s) ^ 2)
      (xiSq (Fintype.card J) (Fintype.card ι) k β gb gam ψ1 ch la lam2 nk)

structure Dom (S : Source Ξ ι) (ρ cap gb η1 m0 v0 : ℝ) (A : Tests Y V Λ Ξ)
    (W : J → V × Λ → (ι → ℝ) → ℝ) (e e' : J → V × Λ → Ξ → ℝ) (c : StepC) : Prop where
  P0_pos : ∀ j a l, 0 < A.P0 j a l
  P0_sum : ∀ j a, ∑ l, A.P0 j a l = 1
  pa_nonneg : ∀ j a l ξ, 0 ≤ A.pa j a l ξ
  pr_nonneg : ∀ j a l ξ, 0 ≤ A.pr j a l ξ
  total : ∀ j a ξ, ∑ l, (A.pa j a l ξ + A.pr j a l ξ) = 1
  fam : Fam ρ A.act W
  g_le : ∀ j a l, A.g j a l ≤ gb
  vt_le : ∀ j b, normSq (A.act.vt ρ j b) ≤ c.β
  gam_le : ∀ j a l, A.g j a l / (1 - A.g j a l) ≤ c.gam
  one_le : 1 ≤ c.ω1
  W_l2 : ∀ j b, ∫ y, W j b y ^ 2 ∂(gaussian ι) ≤ c.ω1 ^ 2
  ψ_nonneg : 0 ≤ c.ψ1
  ψ_l2 : ∀ j b, ∫ y, (W j b y - W0 ρ A.act j b y) ^ 2 ∂(gaussian ι) ≤ c.ψ1 ^ 2
  W_mean : ∀ j b, |∫ y, W j b y ∂(gaussian ι) - 1| ≤ c.μ1
  mean1 : ∀ j a, |∑ l, A.P0 j a l * ((1 - A.g j a l) * (∫ y, W j (a, l) y ∂(gaussian ι) - 1))| ≤ m0
  mean2 : ∀ j a, ∑ l, A.P0 j a l * ((1 - A.g j a l) * (∫ y, W j (a, l) y ∂(gaussian ι) - 1) ^ 2) ≤ v0
  b_pos : ∀ j b ξ, 0 < bW ρ A.act W j b (S.x ξ)
  dom_a : ∀ j a l ξ, |A.theta ρ j a (S.x ξ)| ≤ cap →
    A.pa j a l ξ ≤ A.P0 j a l * (aI ρ A.act j (a, l) (S.x ξ) + e j (a, l) ξ)
  dom_r : ∀ j a l ξ, |A.theta ρ j a (S.x ξ)| ≤ cap →
    A.pr j a l ξ ≤ A.P0 j a l * (bW ρ A.act W j (a, l) (S.x ξ) + e' j (a, l) ξ)
  rel_a : ∀ j b ξ, |e j b ξ| ≤ η1 * aI ρ A.act j b (S.x ξ)
  rel_r : ∀ j b ξ, |e' j b ξ| ≤ η1 * bW ρ A.act W j b (S.x ξ)
  mass_ge : ∀ j a ξ,
    1 ≤ ∑ l, A.P0 j a l * (aI ρ A.act j (a, l) (S.x ξ) + bW ρ A.act W j (a, l) (S.x ξ))
  ee_nonneg : ∀ j a ξ, 0 ≤ ∑ l, A.P0 j a l * (e j (a, l) ξ + e' j (a, l) ξ)
  clip : ∀ j a, ∃ Φ, Test Y j Φ c.m1c c.m2c ∧ ∀ ξ,
    ∑ l, A.P0 j a l * (aI ρ A.act j (a, l) (S.x ξ) + e j (a, l) ξ +
      (bW ρ A.act W j (a, l) (S.x ξ) + e' j (a, l) ξ)) - 1 ≤ smooth ρ Φ (S.x ξ)
  rho : ∀ j a, ∃ Φ, Test Y j Φ c.m1r c.m2r ∧ ∀ ξ,
    ∑ l, A.P0 j a l * (e j (a, l) ξ ^ 2 / aI ρ A.act j (a, l) (S.x ξ) +
      e' j (a, l) ξ ^ 2 / bW ρ A.act W j (a, l) (S.x ξ)) ≤ smooth ρ Φ (S.x ξ)
  cap : ∀ j a, ∃ Φ, Test Y j Φ c.m1t c.m2t ∧
    ∀ x, (if cap < |A.theta ρ j a x| then (1 : ℝ) else 0) ≤ smooth ρ Φ x

noncomputable def RR (S : Source Ξ ι) (ρ : ℝ) (A : Tests Y V Λ Ξ) (W : J → V × Λ → (ι → ℝ) → ℝ)
    (e e' : J → V × Λ → Ξ → ℝ) : St ι J (V × Λ) → ℝ :=
  Dens S ρ A (fun j b ξ => aI ρ A.act j b (S.x ξ) + e j b ξ)
    fun j b ξ => bW ρ A.act W j b (S.x ξ) + e' j b ξ

open Classical in
noncomputable def Rg (S : Source Ξ ι) (ρ cap : ℝ) (A : Tests Y V Λ Ξ) (s : St ι J (V × Λ)) : ℝ :=
  ∑ ξ, S.w ξ * if Ad.Good ρ cap A.act s.1 (S.x ξ) then
    lik S ρ A (fun j b ξ => A.pa j b.1 b.2 ξ / A.P0 j b.1 b.2)
      (fun j b ξ => A.pr j b.1 b.2 ξ / A.P0 j b.1 b.2) s ξ else 0

def Inc (A : Tests Y V Λ Ξ) (f : St ι J (V × Λ) → ℝ) (c k : ℝ) : Prop :=
  ∃ X : St ι J (V × Λ) → ℝ, (∀ d, Measurable fun y => X (d, y)) ∧
    (∀ s j b, s.1 j = none → Integrable (fun z => X (accU Y s j b z)) (gaussian ι)) ∧
    (∀ s j a, s.1 j = none → EstepL A X s j a ≤ X s + k) ∧ (∀ s, f s ≤ X s) ∧
    X (init ι J (V × Λ)) ≤ c

def SpecX (Ξ ι J V Λ : Type) [Fintype Ξ] [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
    [Fintype Λ] : Prop :=
  ∀ (Y : Layout ι J) (S : Source Ξ ι) (ρ cap gb η1 m0 v0 η μ ω eb mc : ℝ) (A : Tests Y V Λ Ξ)
    (W : J → V × Λ → (ι → ℝ) → ℝ) (e e' : J → V × Λ → Ξ → ℝ) (c : StepC) (P : Type) [Fintype P]
    (nc : NormC P) (G : P → (ι → ℝ) → ℝ) (tc tt : P → ℝ), Dom S ρ cap gb η1 m0 v0 A W e e' c →
    (∀ π, Tame (G π)) → (∀ y, S.F ρ y = 1 + ∑ π, G π y) → (∀ π, 1 ≤ nc.q π) → (∀ π, 0 < nc.N π) →
    (∀ π, ∫ y, G π y ^ (2 * nc.q π) ∂(gaussian ι) ≤ nc.N π ^ (2 * nc.q π)) →
    0 ≤ η1 → (1 + η1) ^ Fintype.card J ≤ 1 + η → η < 1 →
    0 ≤ c.μ1 → (1 + c.μ1) ^ Fintype.card J ≤ 1 + μ → c.ω1 ^ Fintype.card J ≤ ω →
    0 ≤ c.β → Real.exp (Fintype.card J * c.β) ≤ eb → 0 ≤ m0 → 0 ≤ v0 →
    0 ≤ c.m1c → 0 ≤ c.m2c → 0 ≤ c.m1r → 0 ≤ c.m2r → 0 ≤ c.m1t → 0 ≤ c.m2t →
    (∀ π, 0 < tc π) → (∀ π, 0 < tt π) → μ + ∑ π, tc π < 1 → 0 ≤ mc →
    c.m1c * (1 + η) * (1 - μ + ∑ π, tc π) ≤ mc * (1 - η) * (1 - μ - ∑ π, tc π) →
    let Pf := PP ρ A.act W (S.F ρ)
    let R := RR S ρ A W e e'
    (∀ s, 0 < Pf s) ∧ (∀ s, (1 - η) * Pf s ≤ R s ∧ R s ≤ (1 + η) * Pf s) ∧
    (∀ d, Measurable fun y => Rg S ρ cap A (d, y)) ∧
    (∀ s, 0 ≤ Rg S ρ cap A s ∧ Rg S ρ cap A s ≤ R s ∧ Rg S ρ cap A s ≤ Rp S ρ A s) ∧
    (∀ s, Rp S ρ A.simulated s = QQ Y (S.F ρ) s) ∧ (∀ s, 0 < Rp S ρ A.simulated s) ∧
    Sup A (fun s => -Rp S ρ A.simulated s) ∧ Rp S ρ A.simulated (init ι J (V × Λ)) = 1 ∧
    Pot A (fun s => (EWd W s.1 - 1) ^ 2)
      (Fintype.card J * (2 * μ * (1 + μ) * m0 + (1 + μ) ^ 2 * v0)) ∧
    Pot A (fun s => R s / (1 + mc) ^ nused s.1)
      (1 + Fintype.card J * (((1 + η) * c.m2c + mc) * zOf nc ω eb tc)) ∧
    Inc A (fun s => (R s - Pf s) ^ 2 / Pf s)
      (Fintype.card J * (((1 + η) ^ 2 * c.m2r + 4 * η * c.m2c) * zOf nc ω eb tc))
      (((1 + η) ^ 2 * c.m1r + 4 * η * c.m1c) * (1 + μ + ∑ π, tc π)) ∧
    Pot A (fun s => Rp S ρ A s - Rg S ρ cap A s)
      (Fintype.card J * ((1 + η) * (c.m1t * (1 + μ + ∑ π, tt π) + c.m2t * zOf nc ω eb tt)))

structure Close {P : Type} [Fintype P] (n H a2 : ℕ) (gb η1 m0 v0 : ℝ) (c : StepC) (nc : NormC P)
    (s0 σ eps : ℝ) where
  (η μ μχ ω eb mc sW χ α1 α2 α3 Lo sr : ℝ)
  (tc tt : P → ℝ)
  ns : ℕ
  t : ℕ → P → ℝ
  Wc : ℕ → ℝ
  θ : ℕ → ℕ
  del : ℕ → ℝ
  (ch la lam2 ξ : ℕ → ℝ)
  gb_nonneg : 0 ≤ gb
  gb_lt : gb < 1
  signs : 0 ≤ c.β ∧ 0 ≤ c.gam ∧ 0 ≤ c.μ1 ∧ 0 ≤ c.m1c ∧ 0 ≤ c.m2c ∧ 0 ≤ c.m1r ∧ 0 ≤ c.m2r ∧
    0 ≤ c.m1t ∧ 0 ≤ c.m2t ∧ 0 ≤ mc ∧ 0 < nc.NA ∧ 0 < sW ∧ 0 < μχ ∧ 0 < α1 ∧ 0 < α2 ∧ 0 < α3
  q_pos : ∀ π, 1 ≤ nc.q π
  N_pos : ∀ π, 0 < nc.N π
  hη1 : 0 ≤ η1 ∧ (1 + η1) ^ n ≤ 1 + η ∧ η + n * mc ≤ 1 / 2
  hμ : (1 + c.μ1) ^ n ≤ 1 + μ ∧ μ ≤ 1 / 4 ∧ 0 ≤ m0 ∧ 0 ≤ v0 ∧
    n * (2 * μ * (1 + μ) * m0 + (1 + μ) ^ 2 * v0) ≤ μχ ^ 2
  hω : c.ω1 ^ n ≤ ω
  heb : Real.exp (n * c.β) ≤ eb
  tc_pos : ∀ π, 0 < tc π
  tt_pos : ∀ π, 0 < tt π
  tc_lt : μ + ∑ π, tc π < 1
  hmc : c.m1c * (1 + η) * (1 - μ + ∑ π, tc π) ≤ mc * (1 - η) * (1 - μ - ∑ π, tc π)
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
  hχ : μχ + ∑ k ∈ nc.K1, ξ k + (ω * sW + 1) * nc.NA ≤ χ
  hα1 : χ ^ 2 ≤ α1 ^ 2 * (1 - ∑ π, t 0 π)
  hL : 0 < Lo ∧ Dsh (∑ π, t 0 π) μ (η + n * mc) ≤ 1 ∧
    Lo ≤ (1 - ∑ π, t 0 π) * (1 - Dsh (∑ π, t 0 π) μ (η + n * mc)) ^ (a2 + 2)
  hsr : 0 ≤ sr ∧ (a2 + 2) * (a2 + 1) / 2 * (1 + Dsh (∑ π, t 0 π) μ (η + n * mc)) ^ a2 *
      ((α1 + α2 + α3) / α2 * (1 + Dsh (∑ π, t 0 π) μ 0)) *
      (((1 + η) ^ 2 * c.m1r + 4 * η * c.m1c) * (1 + μ + ∑ π, tc π)) ≤ sr * Lo
  hα3 : (n * mc * (1 + η) * (1 + μ + ∑ π, t 0 π)) ^ 2 ≤ α3 ^ 2 * (1 - ∑ π, t 0 π)
  hs0 : 1 + del 0 + (a2 + 2) * (n * (((1 + η) * c.m2c + mc) * zOf nc ω eb tc) +
        (1 + 2 * ∑ π, t ns π) * del ns) +
      (a2 + 2) * (a2 + 1) / 2 *
        (((α1 + α2 + α3) * (α1 + α3) + (α1 + α2 + α3) / α2 * (1 + Dsh (∑ π, t 0 π) μ 0) *
            (n * (((1 + η) ^ 2 * c.m2r + 4 * η * c.m2c) * zOf nc ω eb tc))) *
            (1 + Dsh (∑ π, t 0 π) μ (η + n * mc)) ^ a2 +
          ∑ i ∈ range ns, del i * (1 + ∑ π, t (i + 1) π) *
            Dsh (∑ π, t (i + 1) π) μ (η + n * mc) ^ 2 *
            (1 + Dsh (∑ π, t (i + 1) π) μ (η + n * mc)) ^ a2) ≤ s0
  hσ : (1 + mc) ^ (a2 + 2) * (1 + sr) ≤ σ
  heps : (1 + η) * ((1 + μ + 2 * ∑ π, t ns π) * del ns +
        (∑ π, t ns π) * (eb ^ ((θ ns + 1) * (θ ns + 2) / 2) / Wc ns ^ θ ns)) +
      n * ((1 + η) * (c.m1t * (1 + μ + ∑ π, tt π) + c.m2t * zOf nc ω eb tt)) ≤ eps

def SpecBlock (Ξ ι J V Λ : Type) [Fintype Ξ] [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
    [Fintype Λ] : Prop :=
  ∀ (Y : Layout ι J) (S : Source Ξ ι) (ρ cap gb η1 m0 v0 s0 σ eps : ℝ) (d : ℕ → ℝ) (U : Matrix ι ι ℝ)
    (A : Tests Y V Λ Ξ) (W : J → V × Λ → (ι → ℝ) → ℝ) (e e' : J → V × Λ → Ξ → ℝ) (c : StepC)
    (P : Type) [Fintype P] (nc : NormC P) (n a2 : ℕ), Flat U → Fintype.card J ≤ n →
    Dom S ρ cap gb η1 m0 v0 A W e e' c → NormOK (S.F ρ) d U nc →
    Close n (Fintype.card ι) a2 gb η1 m0 v0 c nc s0 σ eps → BlockPot S ρ A (a2 + 2) s0 σ eps

end Mldsa.LawG.Lb
