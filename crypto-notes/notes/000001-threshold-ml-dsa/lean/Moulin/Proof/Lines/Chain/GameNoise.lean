import Common.Tools.Prog
import Moulin.Proof.Gauss.Numbers.Bridge
import Moulin.Proof.Oracle.Lifted.Base
import MoulinMajority.Lines.Model.Functions
open Moulin.Proof.Renyi
set_option linter.unusedSectionVars false
variable [_root_.Moulin.Proof.Lines.Kit]
noncomputable section
namespace Moulin.Proof.Lines.Game
open Classical MeasureTheory ProbabilityTheory
open MoulinTracked.Rejection (Source noise)
open Moulin.Rejection (RealPair)
open scoped ENNReal NNReal

def splitEquiv : ((Fin 1280 → ℝ) × (Fin 1536 → ℝ)) ≃ᵐ (Fin 2816 → ℝ) :=
  (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin 1280 ⊕ Fin 1536 => ℝ)).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ => ℝ) finSumFinEquiv)
theorem split_left (x : (Fin 1280 → ℝ) × (Fin 1536 → ℝ)) (k : Fin 1280) : splitEquiv x ⟨k, by omega⟩ = x.1 k := by
  have : (⟨k, by omega⟩ : Fin 2816) = finSumFinEquiv (m := 1280) (n := 1536) (Sum.inl k) := Fin.ext rfl
  rw [this]
  simp only [splitEquiv, MeasurableEquiv.coe_trans, Function.comp_apply, MeasurableEquiv.piCongrLeft, MeasurableEquiv.coe_mk,
    Equiv.piCongrLeft_apply_apply]
  rfl
theorem split_right (x : (Fin 1280 → ℝ) × (Fin 1536 → ℝ)) (k : Fin 1536) : splitEquiv x ⟨1280 + k, by omega⟩ = x.2 k := by
  have : (⟨1280 + k, by omega⟩ : Fin 2816) = finSumFinEquiv (m := 1280) (n := 1536) (Sum.inr k) := Fin.ext rfl
  rw [this]
  simp only [splitEquiv, MeasurableEquiv.coe_trans, Function.comp_apply, MeasurableEquiv.piCongrLeft, MeasurableEquiv.coe_mk,
    Equiv.piCongrLeft_apply_apply]
  rfl
theorem gamma_split : ((γ (Fin 1280)).prod (γ (Fin 1536))).map splitEquiv = γ (Fin 2816) := by
  have h1 := (measurePreserving_sumPiEquivProdPi_symm (X := fun _ : Fin 1280 ⊕ Fin 1536 => ℝ)
    (fun (_ : Fin 1280 ⊕ Fin 1536) => (γ1 : Measure ℝ))).map_eq
  have h2 := Measure.pi_map_piCongrLeft (β := fun _ : Fin (1280 + 1536) => ℝ) (finSumFinEquiv (m := 1280) (n := 1536))
    (fun (_ : Fin (1280 + 1536)) => (γ1 : Measure ℝ))
  unfold γ
  rw [splitEquiv, MeasurableEquiv.coe_trans, ← Measure.map_map (MeasurableEquiv.measurable _) (MeasurableEquiv.measurable _),
    h1, h2]
theorem pi_scale {ι : Type} [Fintype ι] (c : ℝ) (v : ℝ≥0) :
    (Measure.pi fun _ : ι => gaussianReal 0 v).map (fun x => c • x) = Measure.pi fun _ => gaussianReal 0 (⟨c ^ 2, sq_nonneg _⟩ * v) := by
  have e : (fun x : ι → ℝ => c • x) = fun x i => (fun y : ℝ => c * y) (x i) := rfl
  rw [e, Measure.pi_map_pi fun _ => (measurable_const_mul c).aemeasurable]
  congr 1; funext i
  rw [gaussianReal_map_const_mul, mul_zero]
  congr 1
variable {Pub Sec : Type} {m : ℕ} (N : _root_.MoulinTracked.Rejection.Source Pub Sec m)
theorem noise_scaled (u₁ u₂ : ℝ) :
    (noise N).map (fun ε : RealPair => ((u₁ • ε.1, u₂ • ε.2) : RealPair)) =
      (γ (Fin 2816)).map fun z => (((u₁ * √(N.variance / N.split)) • fun k : Fin 1280 => z ⟨k, by omega⟩,
        (u₂ * √(N.variance / N.split)) • fun k : Fin 1536 => z ⟨1280 + k, by omega⟩) : RealPair) := by
  set s := √(N.variance / N.split)
  have p (x : (Fin 1280 → ℝ) × (Fin 1536 → ℝ)) : ((u₁ * s) • (fun k : Fin 1280 => splitEquiv x ⟨k, by omega⟩),
      (u₂ * s) • (fun k : Fin 1536 => splitEquiv x ⟨1280 + k, by omega⟩)) = ((u₁ * s) • x.1, (u₂ * s) • x.2) := by
    simp only [split_left, split_right]
  rw [← gamma_split, Measure.map_map (by fun_prop) splitEquiv.measurable]
  have e : ((fun z : Fin 2816 → ℝ => (((u₁ * s) • fun k : Fin 1280 => z ⟨k, by omega⟩,
      (u₂ * s) • fun k : Fin 1536 => z ⟨1280 + k, by omega⟩) : RealPair)) ∘ splitEquiv) =
      Prod.map (fun x : Fin 1280 → ℝ => (u₁ * s) • x) (fun x : Fin 1536 → ℝ => (u₂ * s) • x) := by
    funext x; exact p x
  rw [e, ← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop), noise, Common.normal, Common.normal]
  change Measure.map (Prod.map (fun x : Fin 1280 → ℝ => u₁ • x) (fun x : Fin 1536 → ℝ => u₂ • x)) _ = _
  rw [← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop)]
  unfold γ γ1
  rw [pi_scale, pi_scale, pi_scale, pi_scale]
  congr 3 <;> funext _ <;> congr 1 <;> ext
  · change u₁ ^ 2 * ((s ^ 2).toNNReal : ℝ) = (u₁ * s) ^ 2 * 1
    rw [Real.coe_toNNReal _ (sq_nonneg _), mul_one, mul_pow]
  · change u₂ ^ 2 * ((s ^ 2).toNNReal : ℝ) = (u₂ * s) ^ 2 * 1
    rw [Real.coe_toNNReal _ (sq_nonneg _), mul_one, mul_pow]
end Moulin.Proof.Lines.Game
