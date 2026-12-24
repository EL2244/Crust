import MomentMatching.Proof.Hermite
import MomentMatching.Proof.Poisson
import MomentMatching.Proof.Taylor
/-! # The steps of the proof, as statements -/

section
open scoped ENNReal BigOperators Classical Matrix
open MeasureTheory ProbabilityTheory
namespace MomentMatching.Proof
section
variable (h : ℕ) (ε α B : ℝ) (ψ : Rule) {η : ℝ} (E : Env ψ.ψ η) (X : XiData)

noncomputable def PsiE (x : ℝ≥0∞) : ℝ≥0∞ :=
  if x = ⊤ then ⊤ else ENNReal.ofReal (Renyi.Psi α x.toReal)

noncomputable def gg (y : ℝ) : ℝ≥0∞ :=
  max (PsiE α (1 + Dp h ε B ψ E X y)) (PsiE α (1 - Dm h ε B ψ E X y))

noncomputable def XiB : ℝ≥0∞ :=
  ENNReal.ofReal (α ^ 2 / 2) * expE (ENNReal.ofReal α * Dp h ε B ψ E X (X.y 0)) * Lp h ε B ψ E ^ 2 +
    4 * h * ENNReal.ofReal (e1r ε) * ∑' i, γ1 (Set.Ioi (X.y i)) * gg h ε α B ψ E X (X.y (i + 1))

end
section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {G κ : Type} [AddCommGroup G] [Fintype G] [Fintype κ] [DecidableEq κ]

def MaskedSumForm : Prop :=
  ∀ (ι G κ : Type) [Fintype ι] [DecidableEq ι] [AddCommGroup G] [Fintype G] [Fintype κ] [DecidableEq κ]
    (Ab : (ι → ℤ) →+ G) (σ : ι → ℝ) (ϖ ε B η α : ℝ) (ψ : Rule) (E : Env ψ.ψ η) (X : XiData)
    (C : Matrix ι ι ℤ) (x : κ → ι → ℝ) (s : ι → ℤ) (o : ι → ℝ) (θ' : κ → (ι → ℤ) → ℝ → ℝ) (w : κ → G),
    Function.Surjective Ab → (∀ k, 0 < σ k) → 0 < ϖ → ϖ < 1 → 0 ≤ ε → ε ≤ 1 / 100 →
    Theta.Good Ab (fun k => ϖ / √2 * σ k) ε → 0 < B → 2 ≤ α → 2 ≤ Fintype.card κ → 0 < pr ψ.ψ →
    D0 B ψ E ≤ 0.4 →
    Lsum (Fintype.card κ) B ψ + LD (Fintype.card κ) B ψ E / 2 ≤ 1 → XiOK (Fintype.card κ) B ψ E X →
    (∀ i, nsq σ (cR C (x i)) ≤ (1 - ϖ ^ 2) * B ^ 2) → (∑ i, x i = fun k => (s k : ℝ) + o k) →
    (∀ i, NearS σ (cR C (x i)) B η (θ' i)) →
    SR α (lawP Ab σ ψ θ' w (C *ᵥ s)) (lawQ Ab σ (Fintype.card κ) (cR C o) (∑ i, w i + Ab (C *ᵥ s))) ≤
      1 + XiB (Fintype.card κ) ε α B ψ E X

def OneFlagForm : Prop :=
  ∀ (ι G : Type) [Fintype ι] [DecidableEq ι] [AddCommGroup G] [Fintype G]
    (Ab : (ι → ℤ) →+ G) (σ v : ι → ℝ) (ϖ ε B η α : ℝ) (ψ : Rule) (E : Env ψ.ψ η)
    (θ' : (ι → ℤ) → ℝ → ℝ) (w : G),
    Function.Surjective Ab → (∀ k, 0 < σ k) → 0 < ϖ → ϖ < 1 → 0 ≤ ε → ε ≤ 1 / 100 →
    Theta.Good Ab (fun k => ϖ / √2 * σ k) ε → 0 < B → 2 ≤ α → 0 < pr ψ.ψ → pr ψ.ψ < 1 →
    D0 B ψ E ≤ 0.4 → nsq σ v ≤ (1 - ϖ ^ 2) * B ^ 2 → NearS σ v B η θ' →
    SR α (coin (∑' r, cond (DG σ 0) (fun r => Ab r = w) r * ENNReal.ofReal (acc ψ θ' r)))
        (coin (ENNReal.ofReal (pr ψ.ψ))) ≤ 1 + ENNReal.ofReal (fF α (1 / pr ψ.ψ) (D0 B ψ E) ε)

end

noncomputable def maskDist {m h : ℕ} [NeZero m] (ν : PMF (ZMod m)) : PMF (Fin h → ZMod m) :=
  (Means.indep fun _ : Pairs h => ν).map oSum

def MasksForm : Prop :=
  ∀ (m h : ℕ) [NeZero m] (ν : PMF (ZMod m)) (εm : ℝ), 2 ≤ h → 0 ≤ εm → (∀ k : ZMod m, k ≠ 0 → fhat ν k ≤ εm) →
    (∀ o : Fin h → ZMod m, ∑ i, o i = 0 →
      |(m : ℝ) ^ (h - 1) * (maskDist (h := h) ν o).toReal - 1| ≤ ((m : ℝ) * εm) ^ (h - 1)) ∧
    (∑ o : Fin h → ZMod m, if ∑ i, o i = 0 then
      ((m : ℝ) ^ (h - 1))⁻¹ * ((m : ℝ) ^ (h - 1) * (maskDist (h := h) ν o).toReal - 1) ^ 2 else 0) ≤
      ((m : ℝ) * εm ^ 2) ^ (h - 1)

section
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
noncomputable def Yof (σ : ι → ℝ) (hh : ℝ) (co : ι → ℝ) (Z : ι → ℤ) : ι → ℝ := fun k => (Z k + co k) / (√hh * σ k)
noncomputable def aOf (σ v : ι → ℝ) (B : ℝ) : ι → ℝ := fun k => v k / (σ k * B)

noncomputable def uOf (a : κ → ι → ℝ) (Y : ι → ℝ) (x : κ → ι → ℝ) (ξ : κ → ℝ) : κ → ℝ := fun i =>
  (∑ k, a i k * Y k) / √(Fintype.card κ : ℝ) + ∑ k, a i k * (x i k - (∑ j, x j k) / Fintype.card κ) +
    √(1 - ∑ k, a i k ^ 2) * ξ i

noncomputable def cpl (ι κ : Type) [Fintype ι] [Fintype κ] : Measure ((κ → ι → ℝ) × (κ → ℝ)) :=
  (Measure.pi fun _ : κ => Hermite.γ ι).prod (Hermite.γ κ)

noncomputable def Fg (a : κ → ι → ℝ) (g : (κ → ℝ) → ℝ≥0∞) (Y : ι → ℝ) : ℝ≥0∞ :=
  ∫⁻ p, g (uOf a Y p.1 p.2) ∂cpl ι κ
noncomputable def FgR (a : κ → ι → ℝ) (g : (κ → ℝ) → ℝ) (Y : ι → ℝ) : ℝ := ∫ p, g (uOf a Y p.1 p.2) ∂cpl ι κ
noncomputable def prodE (f : ℝ → ℝ) : (κ → ℝ) → ℝ≥0∞ := fun u => ∏ i, ENNReal.ofReal (f (u i))
noncomputable def prodR (f : ℝ → ℝ) : (κ → ℝ) → ℝ := fun u => ∏ i, f (u i)

end

structure Premises {ι G κ : Type} [Fintype ι] [DecidableEq ι] [AddCommGroup G] [Fintype G] [Fintype κ]
    [DecidableEq κ] (Ab : (ι → ℤ) →+ G) (σ : ι → ℝ) (ϖ ε B η : ℝ) (ψ : Rule) (E : Env ψ.ψ η)
    (C : Matrix ι ι ℤ) (x : κ → ι → ℝ) (s : ι → ℤ) (o : ι → ℝ) (θ' : κ → (ι → ℤ) → ℝ → ℝ) : Prop where
  surj : Function.Surjective Ab
  σ0 : ∀ k, 0 < σ k
  ϖ0 : 0 < ϖ
  ϖ1 : ϖ < 1
  ε0 : 0 ≤ ε
  ε1 : ε ≤ 1 / 100
  good : Theta.Good Ab (fun k => ϖ / √2 * σ k) ε
  B0 : 0 < B
  h2 : 2 ≤ Fintype.card κ
  p0 : 0 < pr ψ.ψ
  d0 : D0 B ψ E ≤ 0.4
  cls : ∀ i, nsq σ (cR C (x i)) ≤ (1 - ϖ ^ 2) * B ^ 2
  sum : ∑ i, x i = fun k => (s k : ℝ) + o k
  near : ∀ i, NearS σ (cR C (x i)) B η (θ' i)

def Sandwich : Prop :=
  ∀ (ι G κ : Type) [Fintype ι] [DecidableEq ι] [AddCommGroup G] [Fintype G] [Fintype κ] [DecidableEq κ]
    (Ab : (ι → ℤ) →+ G) (σ : ι → ℝ) (ϖ ε B η : ℝ) (ψ : Rule) (E : Env ψ.ψ η)
    (C : Matrix ι ι ℤ) (x : κ → ι → ℝ) (s : ι → ℤ) (o : ι → ℝ) (θ' : κ → (ι → ℤ) → ℝ → ℝ) (w : κ → G),
    Premises Ab σ ϖ ε B η ψ E C x s o θ' →
    let hh := Fintype.card κ
    let W := ∑ i, w i + Ab (C *ᵥ s)
    let Pl := lawP Ab σ ψ θ' w (C *ᵥ s)
    let Ql := lawQ Ab σ hh (cR C o) W
    let a : κ → ι → ℝ := fun i => aOf σ (cR C (x i)) B
    let Y := Yof σ hh (cR C o)
    ∀ Z, Ab Z = W → Ql Z ≠ 0 ∧
      Fg a (prodE (Rf B (pr ψ.ψ) E.ψm)) (Y Z) ≤ l1 hh ε B ψ E * (Pl Z / Ql Z) ∧
      Pl Z / Ql Z ≤ l1 hh ε B ψ E * Fg a (prodE (Rf B (pr ψ.ψ) E.ψp)) (Y Z)

def Marg : Prop :=
  ∀ (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (a : κ → ι → ℝ) (g : (κ → ℝ) → ℝ≥0∞),
    Nonempty κ → (∀ i, ∑ k, a i k ^ 2 ≤ 1) → Measurable g → ∫⁻ Y, Fg a g Y ∂Hermite.γ ι = ∫⁻ u, g u ∂Hermite.γ κ

def Second : Prop :=
  ∀ (ι G κ : Type) [Fintype ι] [DecidableEq ι] [AddCommGroup G] [Fintype G] [Fintype κ] [DecidableEq κ]
    (Ab : (ι → ℤ) →+ G) (σ : ι → ℝ) (ϖ ε : ℝ) (co : ι → ℝ) (W : G) (a : κ → ι → ℝ) (g : (κ → ℝ) → ℝ≥0∞),
    Function.Surjective Ab → (∀ k, 0 < σ k) → 0 < ϖ → ϖ < 1 → 0 ≤ ε → ε ≤ 1 / 100 →
    Theta.Good Ab (fun k => ϖ / √2 * σ k) ε → 2 ≤ Fintype.card κ → (∀ i, ∑ k, a i k ^ 2 ≤ 1 - ϖ ^ 2) →
    Measurable g →
    let Ql := lawQ Ab σ (Fintype.card κ) co W
    let Y := Yof σ (Fintype.card κ) co
    ENNReal.ofReal (1 / e1r ε) * ∫⁻ y, Fg a g y ∂Hermite.γ ι ≤ ∑' Z, Ql Z * Fg a g (Y Z) ∧
      ∑' Z, Ql Z * Fg a g (Y Z) ≤ ENNReal.ofReal (e1r ε) * ∫⁻ y, Fg a g y ∂Hermite.γ ι ∧
      ∑' Z, Ql Z * Fg a g (Y Z) ^ 2 ≤ ENNReal.ofReal (e1r ε) * ∫⁻ y, Fg a g y ^ 2 ∂Hermite.γ ι

def Tail : Prop :=
  ∀ (ι G : Type) [Fintype ι] [DecidableEq ι] [AddCommGroup G] [Fintype G]
    (Ab : (ι → ℤ) →+ G) (σ : ι → ℝ) (ϖ ε hh : ℝ) (co : ι → ℝ) (W : G) (b : ι → ℝ) (y : ℝ),
    Function.Surjective Ab → (∀ k, 0 < σ k) → 0 < ϖ → ϖ < 1 → 0 ≤ ε → ε ≤ 1 / 100 → 1 ≤ hh →
    Theta.Good Ab (fun k => ϖ / √2 * σ k) ε → ∑ k, b k ^ 2 ≤ 1 - ϖ ^ 2 / 2 →
    ∑' Z, (if y < ∑ k, b k * Yof σ hh co Z k then lawQ Ab σ hh co W Z else 0) ≤
      2 * ENNReal.ofReal (e1r ε) * γ1 (Set.Ioi y)

def PsiT : Prop := ∀ α x : ℝ, 2 ≤ α → -1 ≤ x →
  Renyi.Psi α (1 + x) ≤ α ^ 2 / 2 * x ^ 2 * Real.exp (α * max x 0)

end MomentMatching.Proof
end

section
open scoped ENNReal BigOperators
open MeasureTheory ProbabilityTheory
namespace MomentMatching.Proof
def ExpB (f : ℝ → ℝ) : Prop := ∃ K k : ℝ, ∀ u, |f u| ≤ K * Real.exp (k * |u|)

def DampE : Prop :=
  ∀ (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (a : κ → ι → ℝ) (δ δp δm : ℝ → ℝ),
    Nonempty κ → (∀ i, ∑ k, a i k ^ 2 ≤ 1) → Measurable δ → Measurable δp → Measurable δm →
    ExpB δ → ExpB δp → ExpB δm → (∀ u, δm u ≤ δ u ∧ δ u ≤ δp u) → (∀ u, -1 ≤ δm u) →
    let hh := Fintype.card κ
    let N := fun r => n2 (Tr (ρr hh r) δ)
    let d := fun r => n2 (Tr (ρr hh r) fun u => δp u - δm u)
    let F := FgR a (prodR fun u => 1 + δ u)
    (∫⁻ Y, ENNReal.ofReal ((F Y - 1) ^ 2) ∂Hermite.γ ι) ^ (1 / 2 : ℝ) ≤
        ∑ r ∈ Finset.Icc 1 hh, (hh.choose r : ℝ≥0∞) * N r ^ r ∧
      (∫⁻ Y, ENNReal.ofReal ((FgR a (prodR fun u => 1 + δp u) Y - F Y) ^ 2) ∂Hermite.γ ι) ^ (1 / 2 : ℝ) ≤
        ∑ r ∈ Finset.Icc 1 hh, (hh.choose r : ℝ≥0∞) * ((N r + d r) ^ r - N r ^ r) ∧
      (∫⁻ Y, ENNReal.ofReal ((F Y - FgR a (prodR fun u => 1 + δm u) Y) ^ 2) ∂Hermite.γ ι) ^ (1 / 2 : ℝ) ≤
        ∑ r ∈ Finset.Icc 1 hh, (hh.choose r : ℝ≥0∞) * ((N r + d r) ^ r - N r ^ r)

def PointE : Prop :=
  ∀ (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (a : κ → ι → ℝ) (δ : ℝ → ℝ)
    (Dbar : ℕ → ℝ → ℝ≥0∞) (Rbar : ℝ → ℝ≥0∞) (y : ℝ) (Y : ι → ℝ),
    Nonempty κ → (∀ i, ∑ k, a i k ^ 2 ≤ 1) → Measurable δ → ExpB δ → (∀ u, -1 ≤ δ u) →
    (∀ r, MonotoneOn (Dbar r) (Set.Ici 0)) → MonotoneOn Rbar (Set.Ici 0) →
    (∀ r ∈ Finset.Icc 1 (Fintype.card κ), ∀ z : ℝ,
      ENNReal.ofReal |∫ ξ, δ (z + √(1 - (r : ℝ) / Fintype.card κ) * ξ) ∂γ1| ≤ Dbar r |z|) →
    (∀ z, ENNReal.ofReal (1 + δ z) ≤ Rbar |z|) → 0 ≤ y → (∀ i, |∑ k, a i k * Y k| ≤ y) →
    let hh := Fintype.card κ
    ENNReal.ofReal |FgR a (prodR fun u => 1 + δ u) Y - 1| ≤
        ∑ r ∈ Finset.Icc 1 hh, (hh.choose r : ℝ≥0∞) * ∫⁻ ξ, Dbar r (y / √hh + ρr hh r * |ξ|) ^ r ∂γ1 ∧
      Fg a (prodE fun u => 1 + δ u) Y ≤ ∫⁻ ξ, Rbar (y / √hh + |ξ|) ^ hh ∂γ1

end MomentMatching.Proof
end

section
open scoped ENNReal BigOperators NNReal
open MeasureTheory ProbabilityTheory
namespace MomentMatching.Proof

theorem pdf_shift (B u : ℝ) :
    gaussianPDFReal 0 1 u * Real.exp (B * u - B ^ 2 / 2) = gaussianPDFReal B 1 u := by
  simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero]
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  ring

theorem integral_shift (B : ℝ) (f : ℝ → ℝ) :
    ∫ u, f (u - B) * Real.exp (B * u - B ^ 2 / 2) ∂γ1 = ∫ t, f t ∂γ1 := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  have e : ∀ u, gaussianPDFReal 0 1 u • (f (u - B) * Real.exp (B * u - B ^ 2 / 2)) =
      gaussianPDFReal B 1 u • f (u - B) := fun u => by
    rw [smul_eq_mul, smul_eq_mul, ← pdf_shift B u]; ring
  simp_rw [e]
  rw [← integral_gaussianReal_eq_integral_smul one_ne_zero (f := fun u => f (u - B))]
  have hm : gaussianReal B 1 = (gaussianReal 0 1).map (MeasurableEquiv.addRight B) := by
    rw [MeasurableEquiv.coe_addRight, gaussianReal_map_add_const, zero_add]
  rw [hm, integral_map_equiv]
  simp

theorem integral_Rf (B p : ℝ) (f : ℝ → ℝ) : ∫ u, Rf B p f u ∂γ1 = (∫ t, f t ∂γ1) / p := by
  unfold Rf
  rw [show (fun u => f (u - B) * Real.exp (B * u - B ^ 2 / 2) / p) =
      fun u => (f (u - B) * Real.exp (B * u - B ^ 2 / 2)) * p⁻¹ from funext fun u => div_eq_mul_inv _ _,
    integral_mul_const, integral_shift B f, div_eq_mul_inv]

end MomentMatching.Proof
end

section
open scoped ENNReal BigOperators Classical Matrix
namespace MomentMatching.Proof

def SandwichFin : Prop :=
  ∀ (n : ℕ) (ι G : Type) [Fintype ι] [DecidableEq ι] [AddCommGroup G] [Fintype G]
    (Ab : (ι → ℤ) →+ G) (σ : ι → ℝ) (ϖ ε B η : ℝ) (ψ : Rule) (E : Env ψ.ψ η)
    (C : Matrix ι ι ℤ) (x : Fin (n + 1) → ι → ℝ) (s : ι → ℤ) (o : ι → ℝ)
    (θ' : Fin (n + 1) → (ι → ℤ) → ℝ → ℝ) (w : Fin (n + 1) → G),
    Premises Ab σ ϖ ε B η ψ E C x s o θ' → ∀ Z, Ab Z = ∑ i, w i + Ab (C *ᵥ s) →
    lawQ Ab σ ((n + 1 : ℕ) : ℝ) (cR C o) (∑ i, w i + Ab (C *ᵥ s)) Z ≠ 0 ∧
      Fg (fun i => aOf σ (cR C (x i)) B) (prodE (Rf B (pr ψ.ψ) E.ψm)) (Yof σ ((n + 1 : ℕ) : ℝ) (cR C o) Z) ≤
        l1 (n + 1) ε B ψ E * (lawP Ab σ ψ θ' w (C *ᵥ s) Z /
          lawQ Ab σ ((n + 1 : ℕ) : ℝ) (cR C o) (∑ i, w i + Ab (C *ᵥ s)) Z) ∧
      lawP Ab σ ψ θ' w (C *ᵥ s) Z / lawQ Ab σ ((n + 1 : ℕ) : ℝ) (cR C o) (∑ i, w i + Ab (C *ᵥ s)) Z ≤
        l1 (n + 1) ε B ψ E *
          Fg (fun i => aOf σ (cR C (x i)) B) (prodE (Rf B (pr ψ.ψ) E.ψp)) (Yof σ ((n + 1 : ℕ) : ℝ) (cR C o) Z)

end MomentMatching.Proof
end
