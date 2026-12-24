import RobustTables.Proof.Ahead.Joins
import MoulinTables.Proof.Counts
import Common.Ladder.Main

/-! # The step to the lattice problems -/
noncomputable section
namespace RobustTables
open Common Common.KeyOnly MoulinTables MoulinTables.Wire Firm
open MoulinCores (bits)
open MoulinTables.Sampled (devs_ge)

namespace Rest
/-- Key-only forgery is bounded by the advantages of the two solvers around the forger. -/
theorem endTerm_le {p : Profile} (C C' : Finset p.Party) (Q : ℕ) (A : Adversary p (Bytes × Sig)) (h m : ℕ) :
    endTerm C C' Q A h m ≤ latticeTerm (forger C C' Q A) h m :=
  add_le_add ((Ladder.Main.keyOnlyForgery .rom true Stock.key 55 _).1 Ladder.Main.worlds.1.1) le_rfl
end Rest
attribute [local irreducible] Law.Calls

/-- The bound in numbers ends in MLWE and SelfTargetMSIS, given the reduction to the ideal steps. The forger makes the hash calls of the reduction, and 544 more for
each of its other calls. -/
theorem toLattices_of (r : Reduces) : ToLattices := by
  intro p X d C C' Q ε a A h h' m fine fit dev hQ calls
  have wide := devs_ge fine.ok.profile
  have un : Under 17 p.dev (drawn 17 d) (roundings 17) _ := dev ▸ chainNoise .three d fit (dev ▸ wide.1) (dev ▸ wide.2)
  have one : 1 ≤ Real.exp (bits 88.4) := Real.one_le_exp (Real.rpow_pos_of_pos two_pos _).le
  have c := (r p X C C' Q ε _ _ _ A h h' m fine un one calls).2
  have e := (Joins.inNumbers r chainNoise (MoulinTables.inNumbers Joins.base)).1 p X d C C' Q ε a A h h' m fine fit dev hQ calls
  refine ⟨e.trans ?_, fun key => ?_⟩
  · have f : 0 ≤ factors p.N := by unfold factors; positivity
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left (max_le_max (Rest.endTerm_le ..) le_rfl)
      (Real.rpow_pos_of_pos two_pos _).le)) f
  · have := forgerCalls p C C' Q _ _ _ key c
    rwa [show h + 1088 * m + 544 * (66 * m) = h + 36992 * m by omega] at this

end RobustTables
