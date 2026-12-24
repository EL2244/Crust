import MoulinTables.Statement.Lattices
import Common.Ladder.Main

/-! # The step to the lattice problems -/
noncomputable section
namespace MoulinTables
open Common Common.KeyOnly

theorem toLattices (three : InNumbers) (two : Two.InNumbers) : ToLattices := by
  have k (B) := (Ladder.Main.keyOnlyForgery .rom true Stock.key 55 B).1 Ladder.Main.worlds.1.1
  refine ⟨fun p C C' Q A h m a ok hC hf hQ hA => (three p C C' Q A h m a ok hC hf hQ hA).trans ?_,
    fun p C C' Q A h m a ok hC hf hQ hA => (two p C C' Q A h m a ok hC hf hQ hA).trans ?_⟩
  · have := k (forger C C' Q A)
    gcongr
    unfold endTerm latticeTerm
    linarith
  · have := k (Two.forger C C' Q A)
    gcongr
    unfold Two.endTerm latticeTerm
    linarith

end MoulinTables
