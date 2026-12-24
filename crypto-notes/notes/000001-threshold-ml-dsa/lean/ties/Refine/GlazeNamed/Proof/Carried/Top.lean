import Refine.GlazeNamed.Proof.Carried.Top.Win
import Refine.GlazeNamed.Proof.Carried.Top.Mean
/-! # From single moves to the game -/
namespace Refine.Glaze.Play

theorem carried_of (h : Handles fun _ => True) : Carried := fun _ K A _ hr ho hs hC =>
  ⟨wins_le h K A hr ho hs hC, chance_le K A _ (wins_le h K A hr ho hs hC), fun _ _ => front_counts K A⟩

end Refine.Glaze.Play
