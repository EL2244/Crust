import Common.Hops.Proof.Paced
import Common.Hops.Proof.LawComp
/-! # Reductions whose counts grow with the messages: the theorems -/
namespace Common.Hop
theorem steady : Steady := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => Iff.rfl
theorem grows : Grows := grows_layer
theorem pacedCounts : PacedCounts := paced_counts
theorem pacedCompose : PacedCompose := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ pr a b c => Paced.comp pr a b c
theorem sendingCompose : SendingCompose := fun _ _ _ _ _ _ _ _ _ _ _ _ L L' _ _ _ _ _ a b A N h => by
  rw [composes _ _ _ _ _ _ _ _ _ _ _ _ L L' A]; exact b _ _ (a A N h)
end Common.Hop
