import OutsideTables.Statement.Lattices
import Common.Ladder.Main

/-! # The step to the lattice problems -/
noncomputable section
namespace OutsideTables
open Common Common.KeyOnly
open MoulinTables (latticeTerm factors)

theorem endTerm_le {p : Profile} (C : Finset p.Helper) (Cs : Finset p.Holder) (Q : ℕ) (A : Adversary p (Bytes × Sig)) (h m : ℕ) :
    endTerm C Cs Q A h m ≤ latticeTerm (forger C Cs Q A) h m := by
  have := (Ladder.Main.keyOnlyForgery .rom true Stock.key 55 (forger C Cs Q A)).1 Ladder.Main.worlds.1.1
  unfold endTerm latticeTerm
  linarith
theorem toLattices (steps : InNumbers) (engine : Run.JoinedOnEngine) : ToLattices := by
  refine ⟨fun p C Cs Q A h m a ok hQ hA => (steps p C Cs Q A h m a ok hQ hA).trans ?_,
    fun p F C C' Cs X cap d P k h g h' m u b ε ε' a J fit dev hQ hP => ((engine p F C C' Cs X cap).2 d P k h g h' m u b ε ε' a J fit dev hQ hP).2.trans ?_⟩
  · gcongr
    exact endTerm_le ..
  · have : 0 ≤ factors p.M := by unfold factors; positivity
    gcongr
    exact endTerm_le ..

end OutsideTables
