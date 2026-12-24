import LargeTables.Proof.Engine.Move.Spread
import LargeTables.Proof.Engine.Shift.Same

/-! # The check reads the wires in use only -/
noncomputable section
namespace LargeTables
open Finset Function Classical Common SeedEngine
namespace Setting.Program
variable {G : Setting} {ρ : G.Rg} {P : G.Program} {v : G.Seen} {w w' : G.Slotted}
theorem zsum_congr {μ μ' : ℕ → Fin 14 → G.Λ ρ} {i : ℕ} (h : ∀ j < i, μ j = μ' j) (s : G.σ) : P.zsum ρ v μ i s = P.zsum ρ v μ' i s := by
  induction i with
  | zero => rfl
  | succ i ih => simp only [zsum, ih fun j hj => h j (by omega), h i (by omega)]
variable (g : P.Good) (hρ : ρ ∈ P.rings) (h : ∀ s, P.Same (w s) (w' s))
include g hρ h
theorem alike_folded (s : G.σ) {i : ℕ} (hi : i ≤ (P.blocks ρ).length) : P.folded ρ (w s) v i = P.folded ρ (w' s) v i := folded_congr g (h s).checked hρ v hi
omit g in
theorem alike_blind (s t) : w s ρ (.blind t) = w' s ρ (.blind t) := h s ρ _ (by simp [Used, slice, hρ])
omit g in
theorem alike_gamma : blindAt w ρ = blindAt w' ρ ∧ blindValue w ρ = blindValue w' ρ ∧ gamma w ρ = gamma w' ρ := by
  refine ⟨funext fun s => ?_, ?_, funext fun s => ?_⟩ <;> simp only [gamma, blindAt, blindValue, alike_blind hρ h]
theorem alike_delta (o) : P.delta w v o ρ = P.delta w' v o ρ := funext fun s => by simp only [delta, final, alike_folded g hρ h s le_rfl]
theorem alike_star (o) : P.star w v o ρ = P.star w' v o ρ := by simp only [star, alike_delta g hρ h, (alike_gamma hρ h).2.2]
theorem alike_open : P.trueOpen w v ρ = P.trueOpen w' v ρ := funext fun s => by simp only [trueOpen, final, alike_folded g hρ h s le_rfl]
theorem alike_slope : P.slope ρ v w = P.slope ρ v w' := by
  funext β o ξ
  have e (s) : P.zsum ρ v (P.rise ρ v w ξ) (P.blocks ρ).length s = P.zsum ρ v (P.rise ρ v w' ξ) (P.blocks ρ).length s :=
    zsum_congr (fun j hj => funext fun m => by simp only [rise, side, alike_folded g hρ h _ hj.le]) s
  simp only [slope, e]
theorem alike_stuck (r : P.Runs ρ v) {o o'} (e : o ρ = o' ρ) (I) : P.Stuck w v o ρ I ↔ P.Stuck w' v o' ρ I := by
  simp only [P.stuck_iff v _ r.inj r.top, alike_slope g hρ h, (alike_gamma hρ h).1, e]
omit hρ in
theorem alike_row (z : G.Row ρ) : P.rowValue w z = P.rowValue w' z := by simp only [rowValue, row_congr g (h _).checked]
end Setting.Program
end LargeTables
