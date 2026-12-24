import Refine.ChainDesk.Proof.Deliver
import Refine.ChainDesk.Proof.Truthful
import Refine.ChainDesk.Proof.Heards
import Refine.ChainDesk.Proof.Rooms
import Refine.ChainDesk.Proof.Lines
import Refine.ChainDesk.Proof.Gates
import Refine.ChainDesk.Proof.Wants
/-! # The top theorems -/
namespace Refine.ChainDesk.Main

theorem refines : Refines := fun w _ _ hH _ _ _ _ hP =>
  ⟨fun names p h => place_spec hP names p h, heards w hP, lookups w hH hP, changes w hH hP, rooms w hP,
    lines w hP, gates w hH hP, wants w hH hP, truthful (changes w hH hP)⟩

theorem ensured : Spec.Ensured := Spec.ensured

theorem claim : Claim := ⟨refines, ensured⟩

end Refine.ChainDesk.Main
