import Aggregate.Unregistered.Proof.Inner.BoolInner
open Aggregate.Circuit.Rounds.Zerocheck

open Finset Aggregate.Circuit Aggregate.Circuit.Compact Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot Aggregate.Circuit.Rounds.Circ
open Aggregate.Circuit.Unregistered (fullCirc blockWord sigWord wordAt pubAt pubWord rowOf)

namespace Aggregate.Iop.Inner.Any.BoolK.Wit

theorem zero_fails : ¬ fullCirc.check fun _ => 0 := fun h => by
  have hu : 0 < fullCirc.units.length := by rw [Inner.full_units_length]; norm_num
  obtain ⟨-, e⟩ := Inner.full_unit 0 hu
  have h1 : 1 < fullCirc.units[0].rc.length := by rw [e]; decide
  have := congrFun (congrFun (congrFun (h.1 _ (List.getElem_mem hu) 1 h1) 0) 0) 1
  have r : fullCirc.units[0].rc[1] = RC.getD 1 0 := by
    rw [← e, List.getD_eq_getElem _ _ h1]
  rw [r, show RC.getD 1 0 = 0x8082#64 by decide +kernel] at this
  simp only [Call.prev, one_ne_zero, if_false] at this
  simp [state, rnd, iota, chiStep, Zerocheck.lin, piStep, Zerocheck.rho, theta, colPar, rcBit] at this

end Aggregate.Iop.Inner.Any.BoolK.Wit
