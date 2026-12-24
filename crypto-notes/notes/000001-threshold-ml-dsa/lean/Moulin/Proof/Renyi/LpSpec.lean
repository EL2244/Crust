import Moulin.Model.Renyi.Defs

open MeasureTheory ProbabilityTheory Matrix Finset
open scoped ENNReal NNReal Nat

namespace Moulin.Proof.Renyi

def AllMom {α : Type} [MeasurableSpace α] (μ : Measure α) (g : α → ℝ) : Prop :=
  ∀ p : ℝ≥0∞, p ≠ ⊤ → MemLp g p μ

noncomputable def pairJ {α : Type} [MeasurableSpace α] (μ : Measure α) (q : ℕ) (X Y : α → ℝ) : ℝ :=
  (∫ x, X x ^ (2 * q - 1) * Y x ∂μ) / nrm μ (2 * q) X ^ (2 * q - 2)

noncomputable def jA (q : ℕ) (A : ℝ) (m : ℕ) : ℝ := pairJ γ1 q (fun y => A + h 2 y) (h (2 * m))

def SmoothSpec : Prop :=
  ∀ (α : Type) [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ] (q : ℕ), 1 ≤ q →
    ∀ X Y : α → ℝ, AllMom μ X → AllMom μ Y →
      nrm μ (2 * q) (fun x => X x + Y x) ^ 2 ≤
        nrm μ (2 * q) X ^ 2 + 2 * pairJ μ q X Y + (2 * q - 1) * nrm μ (2 * q) Y ^ 2

structure L3Hyp (q M : ℕ) (ν w θ κ : ℕ → ℝ) : Prop where
  q_pos : 1 ≤ q
  M_pos : 1 ≤ M
  κ_zero : κ 0 = 1
  w_pos : ∀ m ∈ Icc 2 M, 0 < w m
  θ_pos : ∀ m ∈ Icc 2 M, 0 < θ m
  ν_pos : ∀ m ∈ Icc 2 M, 0 < ν m
  ν_ge : ∀ m ∈ Icc 2 M, nrm γ1 (2 * q) (h (2 * m)) ≤ ν m
  w_sum : ∑ m ∈ Icc 2 M, w m ≤ 1
  κ_ge : ∀ m ∈ Icc 2 M, ((2 * q - 1) / w m + θ m) * ν m ^ 2 ≤ κ m ^ 2
  κ_one : ∀ A : ℝ, nrm γ1 (2 * q) (fun y => A + h 2 y) ^ 2 - A ^ 2
    + ∑ m ∈ Icc 2 M, jA q A m ^ 2 / (θ m * ν m ^ 2) ≤ κ 1 ^ 2

def OneVar (p : ℝ) (M : ℕ) (ψ : ℕ → ℝ → ℝ) (κ : ℕ → ℝ) : Prop :=
  ∀ a : ℕ → ℝ, nrm γ1 p (fun y => ∑ m ∈ range (M + 1), a m * ψ m y) ^ 2 ≤
    ∑ m ∈ range (M + 1), κ m ^ 2 * a m ^ 2

def L3Spec : Prop :=
  ∀ (q M : ℕ) (ν w θ κ : ℕ → ℝ), L3Hyp q M ν w θ κ → OneVar (2 * q) M (fun m => h (2 * m)) κ

def TensorSpec : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (p : ℝ), 2 ≤ p → ∀ (M : ℕ) (ψ : ι → ℕ → ℝ → ℝ)
    (κ : ι → ℕ → ℝ), (∀ i m, AllMom γ1 (ψ i m)) → (∀ i m, Measurable (ψ i m)) →
    (∀ i, OneVar p M (ψ i) (κ i)) →
    ∀ (T : Finset (ι → ℕ)), (∀ m ∈ T, ∀ i, m i ≤ M) → ∀ a : (ι → ℕ) → ℝ,
      nrm (γ ι) p (fun x => ∑ m ∈ T, a m * ∏ i, ψ i (m i) (x i)) ^ 2 ≤
        ∑ m ∈ T, a m ^ 2 * ∏ i, κ i (m i) ^ 2

def EvenTensorSpec : Prop :=
  ∀ (q M : ℕ) (ν w θ κ : ℕ → ℝ), L3Hyp q M ν w θ κ →
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (T : Finset (ι → ℕ)), (∀ m ∈ T, ∀ i, m i ≤ M) →
      ∀ a : (ι → ℕ) → ℝ,
      nrm (γ ι) (2 * q) (fun x => ∑ m ∈ T, a m * Hm (fun i => 2 * m i) x) ^ 2 ≤
        ∑ m ∈ T, a m ^ 2 * ∏ i, κ (m i) ^ 2

def TwoPointSpec : Prop :=
  ∀ q : ℕ, 1 ≤ q → OneVar (2 * q) 1 (fun m y => y ^ m) (fun m => √(2 * q - 1) ^ m)

def Nelson1Spec : Prop :=
  ∀ q : ℕ, 1 ≤ q → ∀ M : ℕ, OneVar (2 * q) M h (fun k => √(2 * q - 1) ^ k)

def AddFormulaSpec : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (u : ι → ℝ), ∑ i, u i ^ 2 = 1 → ∀ (k : ℕ) (x : ι → ℝ),
    h k (∑ i, u i * x i) =
      ∑ m ∈ piAntidiag (univ : Finset ι) k,
        (√(k ! / ∏ i, ((m i)! : ℝ)) * ∏ i, u i ^ m i) * Hm m x

variable {ι : Type} [Fintype ι] [DecidableEq ι]

noncomputable def wmarg (I : Finset ι) (W g : (ι → ℝ) → ℝ) (y : ι → ℝ) : ℝ :=
  ∫ z, W z * g (I.piecewise z y) ∂γ ι

noncomputable def marg (I : Finset ι) (g : (ι → ℝ) → ℝ) : (ι → ℝ) → ℝ := wmarg I (fun _ => 1) g

noncomputable def lr (v z : ι → ℝ) : ℝ := Real.exp (v ⬝ᵥ z - v ⬝ᵥ v / 2)

noncomputable def rejW {J : Type} (R : Finset J) (gam : J → ℝ) (v : J → ι → ℝ) (z : ι → ℝ) : ℝ :=
  ∏ j ∈ R, (1 + gam j * (1 - lr (v j) z))

def MargSpec : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (I : Finset ι) (p : ℝ), 1 ≤ p →
    ∀ g : (ι → ℝ) → ℝ, Measurable g → MemLp g (ENNReal.ofReal p) (γ ι) →
      Measurable (marg I g) ∧ MemLp (marg I g) (ENNReal.ofReal p) (γ ι) ∧
        nrm (γ ι) p (marg I g) ≤ nrm (γ ι) p g

def WMargSpec : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (I : Finset ι) (p : ℝ), 2 ≤ p →
    ∀ W g : (ι → ℝ) → ℝ, Measurable W → MemLp W 2 (γ ι) → Measurable g →
      MemLp g (ENNReal.ofReal p) (γ ι) →
      Measurable (wmarg I W g) ∧ MemLp (wmarg I W g) (ENNReal.ofReal p) (γ ι) ∧
        nrm (γ ι) p (wmarg I W g) ≤ nrm (γ ι) 2 W * nrm (γ ι) p g

end Moulin.Proof.Renyi
