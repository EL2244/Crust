import Graupel.Adaptive.Quantum.Proof.StrongAfter.Plan
/-! # The strong form after influenced keys: gate values come from a private oracle -/
noncomputable section
namespace Graupel.Adaptive.After.Strong
open Classical Common Common.Hop Graupel.Falls Graupel.Proof
open Common (Game Nothing)
open Graupel.Adaptive.After.Steady.Spare (worth_play lazy_le' worth_le)
open Graupel.Falls.Wide.Steady.Spare (tab)
namespace Spared
variable (S : Source) {E : Evaluator} (F : Primitives E) (n N : ℕ) {σ : Type}
/-- The step for any game on sums with these oracles. -/
theorem any_le (first host last) (B : Asker S E) :
    let Γ : Game (Wide.Public engine) (Staged Sums.Call.Reply Change S.Choice) Wide.Output :=
      ⟨σ, Sums.Cell, Sums.Cell.Ans, Sums.Cell.law, first, host, last⟩
    Γ.chance ((Steady.eager S F n N).run B) ≤ Γ.chance ((Steady.imitate S F n N).run B) := by
  intro Γ
  rw [← chance_comp, ← chance_comp, chance_eq, chance_eq]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) (lazy_le' fun g => ?_)
  refine ((worth_play ((Steady.eager S F n N).comp Γ) g B).symm.trans (congrArg (·.worth B) (Up.fix_comp (Steady.eager S F n N) Γ g))).trans_le
    ((worth_le S F n N (Γ.fix fun z => g (.inr z)) (fun z => g (.inl z)) B).trans_eq (congrArg _ (funext fun c => Eq.symm ?_)))
  exact (worth_play ((Steady.imitate S F n N).comp Γ) (Steady.Spare.joined g c) B).symm.trans
    (congrArg (·.worth B) (Up.fix_comp (Steady.imitate S F n N) Γ (Steady.Spare.joined g c)))
end Spared
theorem spares : Spares := fun S E F n N _ B _ _ _ => Spared.any_le S F n N (sums S E n).first (sums S E n).host (sums S E n).last B
end Graupel.Adaptive.After.Strong
