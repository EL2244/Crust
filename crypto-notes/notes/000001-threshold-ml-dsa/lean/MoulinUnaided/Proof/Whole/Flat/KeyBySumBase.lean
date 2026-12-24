import Moulin.Proof.Majority.Roster.FlatPlanGates
import MoulinUnaided.Proof.Whole.Flat.KeyByPlanAfter
noncomputable section
namespace MoulinUnaided.Whole.Marking.Spot.Pairs
open Classical Finset Function Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join
open Moulin.Proof.Box (X Ora)
open scoped ENNReal
variable {G : Setup} {gs : Gates G} {x : Lanes} {z : State G} {s : Bool} {y y' : StoredShare}

theorem Marked.of (h : Marked gs x z) (w : gs.Wrote y) (w' : gs.Wrote y') (e : y.of = y'.of) : (gs.record y).of = (gs.record y').of := by
  obtain ⟨g, a, k⟩ := w
  obtain ⟨g', a', k'⟩ := w'
  rw [Gates.record_of a k, Gates.record_of a' k']
  exact ((h.keys g (List.mem_of_getElem? a) g' (List.mem_of_getElem? a')).1 (k.trans (e.trans k'.symm))).2
def On (gs : Gates G) (s : Bool) (y : StoredShare) : Prop := gs.Wrote y ∧ gs.side y.run = s
theorem On.pick (w : On gs s y) : gs.pick s y.run = some (gs.record y).run := Gates.pick_iff.2 ⟨w.1.lt, w.2, rfl⟩
theorem Marked.on (h : Marked gs x z) (w : gs.Wrote y) (e : ∃ g ∈ gs, g.key = y.of ∧ g.side = true) : On gs true y := by
  obtain ⟨g, m, k, s⟩ := e
  obtain ⟨g', a, k'⟩ := id w
  exact ⟨w, (Gates.side_of a).trans (((h.keys g' (List.mem_of_getElem? a) g m).1 (k'.trans k.symm)).1.trans s)⟩
theorem On.but {L} {z' : State G} (w : On gs true y) {of} (e : y.of = of) (n : ∀ r g, gs[r]? = some g → g.key = of → gs.rank r ∉ L) {j}
    (m : (j, gs.record y) ∈ z'.stored ∨ (j, gs.record y) ∈ z'.reports) : (gs.record y).run ∈ (z'.but L).fair :=
  let ⟨g, a, k⟩ := w.1
  List.mem_filter.2 ⟨List.mem_map_of_mem (f := fun x : Party G × StoredShare => x.2.run) (List.mem_append.2 m), decide_eq_true (n _ g a (k.trans e))⟩
variable {z' : State G} (h : Holding gs s z z') (w : On gs s y)
include h w
theorem Holding.sh_on : z'.sh (gs.record y) = z.sh y := funext fun j => by rw [State.sh, h.held _ _ w.pick]; rfl
theorem Holding.sq_on : z'.sq (gs.record y) = z.sq y := funext fun j => by rw [State.sq, h.held _ _ w.pick]; rfl
theorem Holding.keyAt : z'.keyAt (gs.record y) = z.keyAt y := by simp only [State.keyAt, h.sh_on w]; rfl
theorem Holding.recs_on {j} : (j, gs.record y) ∈ z'.stored ↔ (j, y) ∈ z.stored := by
  rw [h.recs, List.mem_filterMap]
  refine ⟨fun ⟨a, m, e⟩ => ?_, fun m => ⟨_, m, by simp [w.pick]⟩⟩
  obtain ⟨_, p, e⟩ := Option.map_eq_some_iff.1 e
  cases (Prod.mk.inj e).1
  exact Gates.record_inj (s := s) (by simp [p]) (by simp [w.pick]) (Prod.mk.inj e).2 ▸ m
theorem Holding.mem_reports {j} (m : (j, y) ∈ z.reports) : (j, gs.record y) ∈ z'.reports := by
  rw [h.reports, List.mem_filterMap]; exact ⟨_, m, by simp [w.pick]⟩
theorem Holding.fit {A k} : z'.Fit A (gs.record y) k ↔ z.Fit A y k := by simp only [State.Fit, h.sh_on w]; rfl
theorem Holding.whole {A k} : z'.Whole A (gs.record y) k ↔ z.Whole A y k := by
  simp only [State.Whole, h.sh_on w, h.sq_on w, h.recs_on w]; rfl
end MoulinUnaided.Whole.Marking.Spot.Pairs
