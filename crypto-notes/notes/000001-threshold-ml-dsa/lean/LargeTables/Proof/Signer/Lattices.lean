import LargeTables.Statement.Claims
import Common.Ladder.Main

/-! # The step to the lattice problems -/
noncomputable section
namespace LargeTables.Signer
open Common Common.KeyOnly

theorem toLattices_of (h₀ : InNumbers) : ToLattices := by
  intro p C Q A h m g a ok hC hQ hA
  have k := (Ladder.Main.keyOnlyForgery .rom true Stock.key 55 (forger C Q A)).1 Ladder.Main.worlds.1.1
  refine (h₀ p C Q A h m g a ok hC hQ hA).trans ?_
  gcongr
  unfold endTerm MoulinTables.latticeTerm
  linarith

end LargeTables.Signer
