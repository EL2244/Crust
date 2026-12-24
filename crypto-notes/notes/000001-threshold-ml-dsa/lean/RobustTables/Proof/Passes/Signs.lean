import RobustTables.Statement.Both.Blame
import RobustTables.Proof.Both.Signs

/-! # Blame with the run on messages: the signatures of a forger, counted apart from the other moves -/
noncomputable section
namespace RobustTables
open Common MoulinTables Firm Firm.Joint
open MoulinCores (Costs)
open RobustTables.Sworn.Counting (costs_lift costs_talk forger_calls)

theorem lookedSigns : LookedSigns := by
  intro p X J _ _ C U Q g key α A test hA
  refine forger_calls ((Costs.sample _ 0).bind (fun w => (Costs.sample _ 0).bind (fun t => (Costs.sample _ 0).bind (fun k =>
    Costs.bind (a := g) (b := 0) (Costs.via ?_ (Both.Counting.signs_host U Q key hA _)) (fun _ => Costs.map (costs_lift (Costs.zero ..))) le_rfl)
    (zero_add _).le) (zero_add _).le) (zero_add _).le)
  rintro (z | ⟨j, st, S, hs⟩ | ⟨j, sm, l, y⟩)
  · exact Costs.call le_rfl
  · exact Costs.ite (costs_talk S (fun r g e => costs_lift (Costs.zero ..)) (fun _ => Costs.pure _ 0) ..) trivial
  · trivial

end RobustTables
