import Gyre.Party.Many.Proof.SeedDefs
/-! # The places of a move come in stages -/
noncomputable section
namespace Gyre.Party.Many.Seeds
open Common Classical Function Gyre.Party.Seeds
open Gyre.Engine (Setup)
variable {p : Setup} (κ : Fixed) (K : ℕ) (g : Table) (wide : Bool) (ids : Fin p.N → Seed) (links : Fin K → Seed)
theorem place_stages (x : Move p) (st : Drawn.State p) (gh : Ghost) (v : Seed) :
    Stages (place κ K g wide ids links x st gh v) .hedgeSeed .hedge .session := by
  refine ⟨fun d d' ha hb hc => ?_, fun d d' u => ?_, fun d d' ha => ?_⟩
  · funext j; cases x <;> cases j <;> simp only [place, hsd, hdg, ha, hb, hc]
  · cases x <;> simp only [place]
  · cases x <;> simp only [place, hsd, ha, and_self, implies_true]
theorem taken_eq (s : Pt → Bridge.Seed32) (x : Move p) (st : Drawn.State p) (gh : Ghost) (v : Seed) (e : Draw p) :
    taken κ K g wide ids links s x st gh v e = rd (place κ K g wide ids links x st gh v) s e (rd (place κ K g wide ids links x st gh v) s e
      (rd (place κ K g wide ids links x st gh v) s e e)) := rfl
end Gyre.Party.Many.Seeds
