import Graupel.Acyclic.Statement.List
/-! # Graupel with no key cycle: the counts of the list, by computing -/
namespace Graupel.Acyclic
theorem counts_hold : Counts := by
  unfold Counts Ordered
  decide +kernel
end Graupel.Acyclic
