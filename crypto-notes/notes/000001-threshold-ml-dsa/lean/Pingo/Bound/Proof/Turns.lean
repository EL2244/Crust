import Pingo.Bound.Statement.Turns
/-! # Pingo: the turns that hold a signer -/
namespace Pingo.Bound.Proof
open Pingo.Coin (rows)

lemma turns_checked : ∀ ρ ∈ rows, ∀ j < ρ.T, ((Finset.range (if ρ.active = ρ.T then 1 else ρ.T)).filter fun n =>
    ∃ a ∈ Finset.range ρ.active, (n % (if ρ.active = ρ.T then 1 else ρ.T) + a) % ρ.T = j).card =
      if ρ.key = .family then 3 else turns ρ := by decide

open Classical in
theorem activeTurns : ActiveTurns := fun Γ h j => by
  refine Eq.trans (congrArg Finset.card (Finset.filter_congr fun n _ => ⟨?_, ?_⟩)) (turns_checked _ h j j.2)
  · rintro ⟨a, e⟩; exact ⟨a, Finset.mem_range.2 a.2, congrArg Fin.val e⟩
  · rintro ⟨a, ha, e⟩; exact ⟨⟨a, Finset.mem_range.1 ha⟩, Fin.ext e⟩

end Pingo.Bound.Proof
