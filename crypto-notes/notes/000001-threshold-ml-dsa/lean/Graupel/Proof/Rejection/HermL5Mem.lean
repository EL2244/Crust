import Graupel.Proof.Rejection.HermL5Closed
open Graupel.Rejection.Abstract

open Finset Matrix MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace Mldsa.LawG

def AllP {α : Type} [MeasurableSpace α] (μ : Measure α) (f : α → ℝ) : Prop := ∀ p : ℝ≥0, MemLp f p μ

section
variable {α : Type} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ] {f g : α → ℝ}

lemma AllP.mul (hf : AllP μ f) (hg : AllP μ g) : AllP μ fun x => f x * g x := by
  intro p
  haveI : ENNReal.HolderTriple ((2 * p : ℝ≥0) : ℝ≥0∞) ((2 * p : ℝ≥0) : ℝ≥0∞) (p : ℝ≥0∞) := by
    constructor
    rw [ENNReal.coe_mul, ENNReal.mul_inv (Or.inl (by simp)) (Or.inl (by simp)), ← add_mul]
    simp [ENNReal.inv_two_add_inv_two]
  exact MemLp.mul' (hf (2 * p)) (hg (2 * p))

lemma AllP.const (c : ℝ) : AllP μ fun _ => c := fun _ => memLp_const c

lemma AllP.sum {β : Type} (s : Finset β) {F : β → α → ℝ} (hF : ∀ i ∈ s, AllP μ (F i)) :
    AllP μ fun x => ∑ i ∈ s, F i x := fun p => memLp_finset_sum s fun i hi => hF i hi p

lemma AllP.pow (hf : AllP μ f) (n : ℕ) : AllP μ fun x => f x ^ n := by
  induction n with
  | zero => simpa using AllP.const (μ := μ) 1
  | succ n ih => simpa [pow_succ] using ih.mul hf

lemma AllP.div_const (hf : AllP μ f) (c : ℝ) : AllP μ fun x => f x / c := by
  simpa [div_eq_mul_inv] using hf.mul (AllP.const c⁻¹)

lemma AllP.h (hf : AllP μ f) (k : ℕ) : AllP μ fun x => h' k (f x) := by
  unfold h' He'
  refine AllP.div_const ?_ _
  simp only [Polynomial.aeval_eq_sum_range, zsmul_eq_mul]
  exact AllP.sum _ fun i _ => (AllP.const _).mul (hf.pow i)
end

lemma allP_coord {ι : Type} [Fintype ι] (a : ι) : AllP (gaussian ι) fun y => y a := fun p =>
  (memLp_id_gaussianReal (μ := 0) (v := 1) p).comp_measurePreserving
    (measurePreserving_eval (fun _ : ι => gaussian₁) a)

lemma continuous_h (k : ℕ) : Continuous (h' k) :=
  (Polynomial.continuous_aeval (Polynomial.hermite k)).div_const _

theorem herm_frkmem : HermSpec.FrKMem := by
  intro ι _ _ d U k p
  have e : FrK d U 1 k = fun y => d k * ∑ i, (∑ ε : ι → Bool,
      h' k (∑ a, U a i * (sign ε a * y a))) / 2 ^ Fintype.card ι := by
    funext y; rw [herm_closed]; rfl
  rw [e]
  constructor
  · have := continuous_h k
    fun_prop
  · exact ((AllP.const _).mul (AllP.sum _ fun i _ => AllP.div_const (AllP.sum _ fun ε _ =>
      AllP.h (AllP.sum _ fun a _ => (AllP.const _).mul ((AllP.const _).mul (allP_coord a))) k) _)) p

end Mldsa.LawG
