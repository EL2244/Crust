import Gyre.Band.Circuit.Statement
import Gyre.Circuit.Proof.Natural
/-! # The circuit with wide masks commutes with linear maps that keep 1 -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Gyre.Band.Circuit
open Common Classical Finset Gyre.Circuit Gyre.Circuit.Nat
variable {S S' : Type} [AddCommGroup S] [Module Fq S] [One S] [AddCommGroup S'] [Module Fq S'] [One S']
  {φ : S →ₗ[Fq] S'} (h1 : φ 1 = 1)
attribute [local irreducible] opens products bitsOf places pack Accepts signature unpack nth matAct scaleAct number rounding
  bandZ bandR Finset.sort
include h1

theorem prepare_nat (A : Mat) (τ : Tape S) :
    prepare A (φ ∘ τ) = (prepare A τ).image φ (Option.map (Ready.map φ)) := by
  unfold prepare
  refine image_bind φ (opens_nat φ (fun i _ => ?_) fun i _ => (map_zero φ).symm) fun o₁ => ?_
  · simp only [nth_nat, map_zero]
  refine match_nat (φ := φ) (χ := (φ ∘ ·)) ?_ fun bit => ?_
  · rw [nth_nat']; exact bitsOf_nat h1 ..
  refine image_bind φ (opens_nat φ (fun i _ => ?_) fun i _ => (map_zero φ).symm) fun o₂ => ?_
  · simp only [nth_nat, factor_nat h1]
  refine image_bind φ (opens_nat φ (fun i _ => ?_) fun i _ => (map_zero φ).symm) fun o₃ => ?_
  · simp only [id, nth_nat, held_nat h1, map_zero]
  refine match_same (φ := φ) fun slot => ?_
  have ey : (fun c : Fin (5 * 256) => number (φ ∘ bit) (23 * slot c + 3) 20 - const 523776) =
      φ ∘ fun c : Fin (5 * 256) => number bit (23 * slot c + 3) 20 - const 523776 := by
    funext c; simp only [Function.comp_apply, number_nat, map_sub, ← const_nat h1]
  have ex : (fun c : Fin (6 * 256) => 16 • (matAct A (fun c : Fin (5 * 256) => number (φ ∘ bit) (23 * slot c + 3) 20
        - const 523776) c + const 261880) + number (φ ∘ bit) (104258 + 4 * c) 4) =
      φ ∘ fun c : Fin (6 * 256) => 16 • (matAct A (fun c : Fin (5 * 256) => number bit (23 * slot c + 3) 20
        - const 523776) c + const 261880) + number bit (104258 + 4 * c) 4 := by
    rw [ey, matAct_nat]
    funext c
    simp only [Function.comp_apply, number_nat, map_add, map_nsmul, ← const_nat h1]
  refine image_bind φ (ψ := fun r => (φ ∘ r.1, r.2)) ?_ fun ⟨e, d⟩ => ?_
  · rw [← rounding_nat h1]
    congr 1
    · funext i; exact nth_nat φ τ _
    · rw [← nth_nat']; exact congrArg nth ex
  · refine congrArg (fun m => Circ.ret (some m)) ?_
    simp only [Ready.map]
    congr 1 <;> (funext c; exact number_nat φ bit _ _)

theorem finish_nat (H : Bytes → Out) (A : Mat) (t : Vec 6 Fq) (s1 : Vec 5 S) (r : Ready S) (mu : Bytes) :
    finish H A t (φ ∘ s1) (Ready.map φ r) mu = (finish H A t s1 r mu).image φ id := by
  unfold finish
  refine image_bind φ (opens_nat φ (fun i h => absurd h (Nat.not_lt_zero i)) fun i _ => ?_) fun o => ?_
  · rw [← pack_nat]
    congr 1
    funext c
    simp only [Ready.map, Pi.sub_apply, Pi.one_apply, Function.comp, map_sub, h1]
  refine image_bind φ (opens_nat φ (fun i h => absurd h (Nat.not_lt_zero i)) fun i _ => ?_) fun o' => ?_
  · rw [apply_ite φ, ← nth_nat, ← nth_nat]
    have e : ((fun k => t k • (1 : S')) - matAct A (φ ∘ s1)) = φ ∘ ((fun k => t k • (1 : S)) - matAct A s1) := by
      funext k; simp only [matAct_nat, Pi.sub_apply, Function.comp, map_sub, map_smul, h1]
    simp only [e, scaleAct_nat, Ready.map, id]
    congr 2 <;> funext k <;> simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Function.comp, map_add, map_sub, map_nsmul]
  refine ite_nat φ ?_ rfl
  refine image_bind φ (opens_nat φ (fun i h => absurd h (Nat.not_lt_zero i)) fun i _ => ?_) fun o'' => ?_
  · simp only [Ready.map]
    rw [← List.map_map, ← List.map_map, ← List.map_append, ← map_zero φ, List.getD_map]
    rfl
  refine ite_nat φ ?_ rfl
  exact image_bind φ (opens_nat φ (fun i h => absurd h (Nat.not_lt_zero i)) fun i _ => nth_nat φ _ i) fun _ => rfl
omit h1 in
theorem natural : Natural := fun _ _ _ _ _ _ _ _ _ h1 => ⟨prepare_nat h1, finish_nat h1⟩
end Gyre.Band.Circuit
