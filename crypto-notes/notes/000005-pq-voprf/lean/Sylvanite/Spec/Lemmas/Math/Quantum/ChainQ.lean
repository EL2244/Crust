import Sylvanite.Spec.Math.Quantum.ChainQ
/-!
Simulation with `logger`: under an `Extends` hypothesis, a successful evaluation gives a log replaying the
computation; `Det` and `Cost` carry over. `verL` is deterministic.
-/
open ENNReal
set_option linter.unusedSectionVars false
namespace Sylvanite
open Sylvanite.Comp hiding pure

namespace Quantum
variable {Q : Type} {R : Q → Type} [DecidableEq Q] {α : Type}
theorem evalLog_logger {p : Comp Q R α} {L l : Log Q R} {o} (hl : Nizk.Extends l L)
    (h : L.evalLog (p.sim logger l) = some o) :
    o.2.evalLog p = some o.1 ∧ Nizk.Extends o.2 L ∧ Nizk.Extends l o.2 := by
  induction p generalizing l with
  | pure a => cases h; exact ⟨rfl, hl, .refl _⟩
  | sample p k _ => cases h
  | query q k ih =>
    obtain ⟨r, h1, h2⟩ := Option.bind_eq_some_iff.1 h
    have e1 : Nizk.Extends (⟨q, r⟩ :: l) L := fun q' r' e => by
      by_cases e' : q' = q
      · subst e'; rw [Log.get_cons_self] at e; cases e; exact h1
      · exact hl _ _ ((Log.get_cons_ne e' _ _).symm.trans e)
    obtain ⟨a, b, c⟩ := ih r e1 h2
    refine ⟨Option.bind_eq_some_iff.2 ⟨r, c _ _ (Log.get_cons_self ..), a⟩, b, fun q' r' e => c _ _ ?_⟩
    by_cases e' : q' = q
    · subst e'; cases (hl _ _ e).symm.trans h1; exact Log.get_cons_self ..
    · exact (Log.get_cons_ne e' _ _).trans e

theorem det_logger {p : Comp Q R α} (h : p.Det) (l) : (p.sim logger l).Det := by
  induction h generalizing l with
  | pure a => exact .pure _
  | query q k _ ih => exact .query _ _ fun r => ih r _

theorem cost_logger {p : Comp Q R α} {w n} (h : p.Cost w n) (l) : (p.sim logger l).Cost w n := by
  induction h generalizing l with
  | pure a n => exact .pure _ _
  | query q k n _ ih => exact .query _ _ _ fun r => ih r _
  | sample p k n _ ih => exact .sample _ _ _ fun b => ih b _

end Quantum

namespace Nizk
open Quantum
variable {St Wit Coins Msg Part Leaf X D Lk : Type} [Fintype X] [Nonempty X] [Fintype D] [Nonempty D]
  [DecidableEq D] [Fintype Lk] [Nonempty Lk] [DecidableEq (QL St Msg Leaf D Lk)]
  {P : Iop St Wit Coins Msg Part Leaf X}
theorem det_verL (v) : (verL Lk P v : Comp _ (AL St Msg Leaf D X Lk) _).Det := by
  unfold verL; split
  · exact (link_rel rel_det).verify P _ _
  · exact .pure _

end Nizk
end Sylvanite
