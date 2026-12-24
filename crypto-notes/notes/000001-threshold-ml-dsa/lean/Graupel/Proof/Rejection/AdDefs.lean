import Graupel.Proof.Rejection.BlockSpec
import Graupel.Proof.Rejection.Tilt
open Graupel.Rejection.Abstract

open MeasureTheory ProbabilityTheory Matrix Finset
open scoped ENNReal

namespace Mldsa.LawG.Ad

variable {Ω : Type} [Fintype Ω] {ι : Type} [Fintype ι] [DecidableEq ι]
variable {J : Type} [Fintype J] [DecidableEq J] {V : Type} {Ξ : Type} [Fintype Ξ]

noncomputable def _root_.Graupel.Rejection.Abstract.Source.Ex (S : Source Ξ ι) (f : (ι → ℝ) → ℝ) : ℝ := ∑ ξ, S.w ξ * f (S.x ξ)

noncomputable def _root_.Graupel.Rejection.Abstract.Source.F (S : Source Ξ ι) (ρ : ℝ) (u : ι → ℝ) : ℝ :=
  S.Ex (fun x => Nd (1 - ρ ^ 2) (u - x)) / Nd 1 u

noncomputable def srcG (L : Law Ω) (ρ : ℝ) (U : Matrix ι ι ℝ) : Source ((ι → Bool) × (ι → Ω)) ι where
  w ξ := (∏ i, L.w (ξ.2 i)) / 2 ^ Fintype.card ι
  x ξ := L.x ρ U ξ.1 ξ.2
  w_nonneg ξ := div_nonneg (prod_nonneg fun i _ => L.w_nonneg _) (by positivity)
  sum_w := by
    have h : ∑ om : ι → Ω, ∏ i, L.w (om i) = 1 := by
      rw [← Fintype.piFinset_univ, ← prod_univ_sum]; simp [L.sum_w]
    rw [Fintype.sum_prod_type]
    simp only [← sum_div, h]
    simp

lemma srcG_Ex (L : Law Ω) (ρ : ℝ) (U : Matrix ι ι ℝ) (f : (ι → ℝ) → ℝ) :
    (srcG L ρ U).Ex f = L.Ex ρ U f := by
  unfold Source.Ex Law.Ex Graupel.Rejection.Abstract.average
  rw [Fintype.sum_prod_type, sum_div]
  refine sum_congr rfl fun ε _ => ?_
  rw [sum_div]
  refine sum_congr rfl fun om _ => ?_
  simp only [srcG]; ring

lemma srcG_F (L : Law Ω) {ρ : ℝ} (hρ : ρ ^ 2 < 1) {U : Matrix ι ι ℝ} (hU : Uᵀ * U = 1) :
    (srcG L ρ U).F ρ = L.F ρ U := by
  funext u
  rw [Source.F, srcG_Ex, density_F L hρ hU, mul_div_cancel_left₀ _ (Nd_pos one_pos u).ne']

structure Acts (Y : Layout ι J) (V : Type) where
  v : J → V → ι → ℝ
  supp : ∀ j a i, i ∉ Y.I j → v j a i = 0
  g : J → V → ℝ
  p : J → V → (ι → ℝ) → ℝ

variable {Y : Layout ι J}

def Acts.sim (A : Acts Y V) : Acts Y V :=
  ⟨fun _ _ _ => 0, fun _ _ _ _ => rfl, A.g, fun j a _ => A.g j a⟩

noncomputable def Acts.S (A : Acts Y V) (ρ : ℝ) (j : J) (a : V) (x : ι → ℝ) : ℝ :=
  logRatio (ρ ^ 2) (A.v j a) x

abbrev Dst (J V : Type) := J → Option (V × Bool)
abbrev St (ι J V : Type) := Dst J V × (ι → ℝ)

def init (ι J V : Type) : St ι J V := (fun _ => none, fun _ => 0)

def accU (Y : Layout ι J) (s : St ι J V) (j : J) (a : V) (z : ι → ℝ) : St ι J V :=
  (Function.update s.1 j (some (a, true)), merge (Y.I j) s.2 z)
def rejU (s : St ι J V) (j : J) (a : V) : St ι J V := (Function.update s.1 j (some (a, false)), s.2)

def nfree (d : Dst J V) : ℕ := (univ.filter fun j => (d j).isNone).card
def nused (d : Dst J V) : ℕ := (univ.filter fun j => (d j).isSome).card

noncomputable def Estep (A : Acts Y V) (f : St ι J V → ℝ) (s : St ι J V) (j : J) (a : V) : ℝ :=
  A.g j a * ∫ z, f (accU Y s j a z) ∂(gaussian ι) + (1 - A.g j a) * f (rejU s j a)

structure SupG (A : Acts Y V) (σ : ℝ) (f : St ι J V → ℝ) : Prop where
  meas : ∀ d, Measurable fun y => f (d, y)
  int : ∀ s j a, s.1 j = none → Integrable (fun z => f (accU Y s j a z)) (gaussian ι)
  le : ∀ s j a, s.1 j = none → Estep A f s j a ≤ σ * f s

abbrev Sup (A : Acts Y V) (f : St ι J V → ℝ) : Prop := SupG A 1 f

def Pot (A : Acts Y V) (f : St ι J V → ℝ) (c : ℝ) : Prop :=
  ∃ Λ, Sup A Λ ∧ (∀ s, 0 ≤ Λ s) ∧ (∀ s, f s ≤ Λ s) ∧ Λ (init ι J V) ≤ c

noncomputable def n1 (φ t : ℝ) : ℝ := (√(2 * Real.pi * φ))⁻¹ * Real.exp (-t ^ 2 / (2 * φ))

noncomputable def nI (ρ : ℝ) (A : Acts Y V) (j : J) (a : V) (y x : ι → ℝ) : ℝ :=
  ∏ i ∈ Y.I j, n1 (1 - ρ ^ 2) (y i - A.v j a i - x i) / n1 1 (y i)

noncomputable def lik (ρ : ℝ) (A : Acts Y V) (al be : J → V → (ι → ℝ) → ℝ) (s : St ι J V)
    (x : ι → ℝ) : ℝ :=
  ∏ j, match s.1 j with
    | none => 1
    | some (a, true) => al j a x / A.g j a * nI ρ A j a s.2 x
    | some (a, false) => be j a x / (1 - A.g j a)

noncomputable def Dens (S : Source Ξ ι) (ρ : ℝ) (A : Acts Y V)
    (al be : J → V → (ι → ℝ) → ℝ) (s : St ι J V) : ℝ := S.Ex (lik ρ A al be s)

noncomputable def Rp (S : Source Ξ ι) (ρ : ℝ) (A : Acts Y V) : St ι J V → ℝ :=
  Dens S ρ A A.p fun j a x => 1 - A.p j a x

def Tame (G : (ι → ℝ) → ℝ) : Prop :=
  Measurable G ∧ ∃ C K : ℝ, ∀ y, |G y| ≤ C * Real.exp (K * ∑ i, |y i|)

def isAcc : Option (V × Bool) → Bool
  | some (_, true) => true
  | _ => false
def isRej : Option (V × Bool) → Bool
  | some (_, false) => true
  | _ => false

def AccC (Y : Layout ι J) (d : Dst J V) : Finset ι := (univ.filter fun j => isAcc (d j)).biUnion Y.I
def RejC (Y : Layout ι J) (d : Dst J V) : Finset ι := (univ.filter fun j => isRej (d j)).biUnion Y.I
def Unt (Y : Layout ι J) (d : Dst J V) : Finset ι := (AccC Y d ∪ RejC Y d)ᶜ

noncomputable def Acts.vt (A : Acts Y V) (ρ : ℝ) (j : J) (a : V) : ι → ℝ := (ρ ^ 2)⁻¹ • A.v j a

noncomputable def psi1 (Smax : ℝ) (u y : ι → ℝ) : ℝ := max (wl u y - Real.exp Smax) 0

noncomputable def ut1 (ρ Smax gb : ℝ) (A : Acts Y V) (j : J) (a : V) (y : ι → ℝ) : ℝ :=
  1 - A.g j a * wl (A.vt ρ j a) y + gb * psi1 Smax (A.vt ρ j a) y

noncomputable def W1 (ρ Smax gb : ℝ) (A : Acts Y V) (j : J) (a : V) (y : ι → ℝ) : ℝ :=
  ut1 ρ Smax gb A j a y / (1 - A.g j a)

noncomputable def uD (ρ : ℝ) (A : Acts Y V) (d : Dst J V) : ι → ℝ :=
  ∑ j, match d j with
    | some (a, true) => A.vt ρ j a
    | _ => 0

noncomputable def WD (ρ Smax gb : ℝ) (A : Acts Y V) (d : Dst J V) (y : ι → ℝ) : ℝ :=
  ∏ j, match d j with
    | some (a, false) => W1 ρ Smax gb A j a y
    | _ => 1

noncomputable def TP (ρ Smax gb : ℝ) (A : Acts Y V) (d : Dst J V) (G : (ι → ℝ) → ℝ) :
    (ι → ℝ) → ℝ := mg (RejC Y d) fun z => WD ρ Smax gb A d z * G (z - uD ρ A d)
noncomputable def TQ (Y : Layout ι J) (d : Dst J V) (G : (ι → ℝ) → ℝ) : (ι → ℝ) → ℝ :=
  mg (RejC Y d) G

noncomputable def PP (ρ Smax gb : ℝ) (A : Acts Y V) (G : (ι → ℝ) → ℝ) (s : St ι J V) : ℝ :=
  mg (Unt Y s.1) (TP ρ Smax gb A s.1 G) s.2
noncomputable def QQ (Y : Layout ι J) (G : (ι → ℝ) → ℝ) (s : St ι J V) : ℝ :=
  mg (Unt Y s.1) (TQ Y s.1 G) s.2
noncomputable def NQ (Y : Layout ι J) (q : ℕ) (G : (ι → ℝ) → ℝ) (s : St ι J V) : ℝ :=
  mg (Unt Y s.1) (fun z => TQ Y s.1 G z ^ (2 * q)) s.2

noncomputable def ell (ρ : ℝ) (A : Acts Y V) (s : St ι J V) : ℝ :=
  Real.exp (s.2 ⬝ᵥ uD ρ A s.1 - normSq (uD ρ A s.1) / 2)

noncomputable def EWd (ρ Smax gb : ℝ) (A : Acts Y V) (d : Dst J V) : ℝ :=
  ∫ z, WD ρ Smax gb A d z ∂(gaussian ι)

noncomputable def aI (ρ : ℝ) (A : Acts Y V) (j : J) (a : V) (x : ι → ℝ) : ℝ :=
  A.g j a * Real.exp (A.S ρ j a x)
noncomputable def bI (ρ Smax gb : ℝ) (A : Acts Y V) (j : J) (a : V) : (ι → ℝ) → ℝ :=
  smooth ρ (ut1 ρ Smax gb A j a)

structure Test (Y : Layout ι J) (j : J) (Φ : (ι → ℝ) → ℝ) (m1 m2 : ℝ) : Prop where
  tame : Tame Φ
  nonneg : ∀ y, 0 ≤ Φ y
  dep : Reads (Y.I j) Φ
  mean : ∫ y, Φ y ∂(gaussian ι) ≤ m1
  m2_nonneg : 0 ≤ m2
  l2 : ∫ y, Φ y ^ 2 ∂(gaussian ι) ≤ m2 ^ 2

end Mldsa.LawG.Ad
