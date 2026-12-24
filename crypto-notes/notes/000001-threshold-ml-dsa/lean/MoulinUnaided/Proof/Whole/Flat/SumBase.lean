import Moulin.Proof.Majority.Roster.FlatPlanGates
import MoulinUnaided.Proof.Whole.Flat.PlanAfter
noncomputable section
namespace MoulinUnaided.Whole.Marking.Spot
open Classical Finset Function Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join
open Moulin.Proof.Box (X Ora)
open scoped ENNReal
variable {G : Setup} {gs : Gates G} {x : Fin 128} {z : State G} {s : Bool} {y y' : StoredShare}

theorem Marked.side (h : Marked gs x z) (w : gs.Wrote y) : gs.side y.run = decide (lineOf z y.of = x) :=
  let ⟨g, e, k⟩ := w; (Gates.side_of e).trans (k ▸ h.line g (List.mem_of_getElem? e))
def On (gs : Gates G) (s : Bool) (y : StoredShare) : Prop := gs.Wrote y ∧ gs.side y.run = s
theorem On.pick (w : On gs s y) : gs.pick s y.run = some (gs.record y).run := Gates.pick_iff.2 ⟨w.1.lt, w.2, rfl⟩
theorem Marked.on (h : Marked gs x z) (w : gs.Wrote y) (e : lineOf z y.of = x) : On gs true y := ⟨w, by simp [h.side w, e]⟩
theorem Marked.key_lt (h : Marked gs x z) (w : gs.Wrote y) : y.of < gs.countP (·.makes) :=
  let ⟨g, e, k⟩ := w; k ▸ (h.below g (List.mem_of_getElem? e)).1
variable {z' : State G} (h : Holding gs s z z') (w : On gs s y)
include h w
theorem Holding.sh_on : z'.sh (gs.record y) = z.sh y := funext fun j => by rw [State.sh, h.held _ _ w.pick]; rfl
theorem Holding.sq_on : z'.sq (gs.record y) = z.sq y := funext fun j => by rw [State.sq, h.held _ _ w.pick]; rfl
theorem Holding.signs (m : Marked gs x z) {a'} (ha : a' ∈ z'.requests) (e : z'.Signs a' (gs.record y).of) :
    ∃ a ∈ z.requests, z.Signs a y.of ∧ a'.m = a.m ∧ a'.mu = a.mu := by
  rw [h.waves, List.mem_filterMap] at ha
  obtain ⟨a, ma, ha⟩ := ha
  obtain ⟨r, p, rfl⟩ := Option.map_eq_some_iff.1 ha
  refine ⟨a, ma, ?_, rfl, rfl⟩
  obtain ⟨u', hu, o, ne, tg⟩ := e
  have len := m.runs.length_eq
  rw [Option.mem_def, h.runs, Gates.getElem?_pick len.symm (fun y => gs.run y.2 y.1) p] at hu
  obtain ⟨u, hu', rfl⟩ := Option.map_eq_some_iff.1 hu
  have lt := (Gates.pick_iff.1 p).1
  have ran : Ran gs gs[a.run] u := by
    have := List.forall₂_iff_get.1 m.runs |>.2 a.run lt (len ▸ lt)
    obtain ⟨_, rfl⟩ := List.getElem?_eq_some_iff.1 hu'
    exact this
  have seats : (gs.run a.run u).parties = u.parties := by cases u <;> rfl
  have own : (gs.run a.run u).of = gs[a.run].own := by
    cases u with
    | keygen => simp [Gates.run, Run.of, lt]
    | batch P k | reshare P k =>
      obtain ⟨g, e, q⟩ := ran.2.2.2
      exact (Gates.record_of e q).trans ((m.keys g (List.mem_of_getElem? e) _ (List.getElem_mem lt)).1 (q.trans ran.1)).2
  obtain ⟨⟨g, e, q⟩, sd⟩ := w
  refine ⟨u, hu', ran.1.trans (((m.keys _ (List.getElem_mem lt) g (List.mem_of_getElem? e)).2 ⟨?_, ?_⟩).trans q), seats ▸ ne, fun i hi => ?_⟩
  · rw [← Gates.side_of e, sd, ← (Gates.pick_iff.1 p).2.1, Gates.side_of (List.getElem?_eq_getElem lt)]
  · rw [← own, o, Gates.record_of e q]
  · have := tg i (seats ▸ hi)
    rw [h.tags, List.mem_filterMap] at this
    obtain ⟨b, mb, hb⟩ := this
    obtain ⟨r', p', hb⟩ := Option.map_eq_some_iff.1 hb
    obtain ⟨b1, b2, b3⟩ := b
    simp only [Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl, rfl⟩ := hb
    exact Gates.pick_inj p' p ▸ mb
omit w in
theorem Holding.place (m : Marked gs x z) {no j} (e : z.stored[no]? = some (j, y)) (w : On gs s y) :
    z'.stored[rank (z.stored.map fun y => gs.side y.2.run) no]? = some (j, gs.record y) := by
  rw [h.recs, getElem?_rank (s := s) (fun a ha => by simp [Gates.pick_isSome, (m.recs a ha).lt]) e w.2, w.pick]; rfl
end MoulinUnaided.Whole.Marking.Spot
