import MoulinTables.Statement.FineKeys
import MoulinTables.Proof.Two.Fine
import MoulinTables.Proof.Keys.Sum

/-! # Many keys: the calls of the key-only forger, counted by signing moves -/
noncomputable section
namespace MoulinTables
open Common Common.KeyOnly Function Classical Keys
open MoulinCores (Costs costs_iff)
open Fine (charge weighed)

/-- A move under a key that the forger runs itself. -/
theorem Keys.whole_fine (key : Key) (s : Setup) (x : s.Call) (t : s.State) (i : Short s t) :
    Costs (fun _ => 1) (s.whole key x t) (544 * (s.signs x).toNat) := by
  cases e : s.signs x
  · cases s with
    | three p C C' Q =>
      refine (Costs.serve ?_ (Fine.quiet C C' Q (c := fun y => (Sum.isLeft y).toNat) (fun _ _ _ => rfl) x e _) _).map
      rintro (y | y) V
      exacts [(Costs.call le_rfl).map, Costs.sample _ _]
    | two p C C' Q =>
      refine (Costs.serve ?_ (Two.Fine.quiet C C' Q (c := fun y => (Sum.isLeft y).toNat) (fun _ _ _ => rfl) x e _) _).map
      rintro (y | y) V
      exacts [(Costs.call le_rfl).map, Costs.sample _ _]
  · exact (whole_kept key 1 s x t i).1

theorem fineKeyed : FineKeyed := by
  intro G s A h n a b g
  have one : Costs (charge (s g).signs 1 544) (atKey s g A) (h + 544 * n) := by
    rw [atKey_eq]
    refine fun key _ => (Counted.serve_kept (I := AllShort s) ?_ (weighed a b 544) _ fun g => short_start _).map
    rintro (x | ⟨l, x⟩) st i
    · exact ⟨(Costs.call le_rfl).map, other_keeps s g key _ _ i⟩
    · refine ⟨?_, other_keeps s g key _ _ i⟩
      rw [otherHost]
      split
      · next e => subst e; exact Costs.map (Costs.call le_rfl)
      · refine Costs.map (Costs.via (c := fun _ => 1) ?_ (whole_fine _ _ x _ (i l)))
        exact fun _ => Costs.call (le_refl 1)
  generalize atKey s g A = B at one
  generalize s g = t at B one
  cases t with
  | three p C C' Q => exact Fine.forger_costs C C' Q one
  | two p C C' Q => exact Two.Fine.forger_costs C C' Q one

end MoulinTables
