import RobustTables.Statement.Sworn.Game

/-! # Accounts, signatures and pair keys: the step to the lattice problems -/
noncomputable section
namespace RobustTables
open Common Common.KeyOnly MoulinTables MoulinTables.Wire Firm Firm.Ledger
attribute [local irreducible] Pr Firm.game Firm.reduce Law.Calls chance price unsworn forger latticeTerm floor factors Firm.Player.Calls

/-- The step to the game with ideal tools, followed by the bound of that game in MLWE and SelfTargetMSIS, read at the counts of the simulator. -/
theorem swornLattices_of (a : SwornStep) (b : ToLattices) : SwornLattices := by
  intro p X Y d C C' Q ε z A h h' m fine ok fit dev hQ calls
  obtain ⟨e, c, -⟩ := a p X Y C C' Q ε (MoulinTables.drawn 17 d) A h h' m fine ok calls
  obtain ⟨e', c'⟩ := b p X d C C' Q ε z _ _ _ _ fine fit dev hQ c
  exact ⟨e.trans (add_le_add le_rfl e'), c'⟩

end RobustTables
