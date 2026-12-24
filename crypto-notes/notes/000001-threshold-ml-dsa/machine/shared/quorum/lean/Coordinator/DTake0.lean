import Coordinator.DThink1
/-! An answer keeps the shape of a party's record. -/
namespace Threshold.Moulin.Out
open E2E hiding Head PartySlot
open MM hiding upd
open E2E.RO Fields Spec Classical
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable {s : Sheet} {D D' D'' : PhaseCoord} {i u : Place} {h h' h'' : PartySlot} {j k : Nat} {a : Bytes} {late : Bool}

def Ok (s : Sheet) (D : PhaseCoord) (i : Place) (h h' : PartySlot) : Prop := PartySlotWf s D i h' ∧ PartySlotGrow h h'
theorem tw_name (w : PartySlotWf s D i h) : Ok s D i h { h with opn := 0, named := true } := by
  have a1 := w.chain; have a2 := w.opn; have a3 := w.last; have a4 := w.ended
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, w.lk⟩, ?_, ?_, ?_, ?_, List.prefix_refl _, ?_, ?_, ?_⟩
  · first | exact w.chain | (simp only [keyed, stage, upd] at *; grind)
  · first | exact w.deep | (have := w.deep; simp only [keyed, stage, upd] at *; grind)
  · first | exact w.keys | (have := w.keys; simp only [keyed, stage, upd] at *; grind)
  · first | exact w.z | (have := w.z; simp only [keyed, stage, upd] at *; grind)
  · first | exact w.opn | (simp only [keyed, stage, upd] at *; grind)
  · first | exact w.last | (simp only [keyed, stage, upd] at *; grind)
  · first | exact w.gave | (have := w.gave; simp only [keyed, stage, upd] at *; grind)
  · first | exact w.marks | (have := w.marks; have := w.gave; simp only [keyed, stage, upd] at *; grind)
  · first | exact w.said | (have := w.said; have := w.gave; simp only [keyed, stage, upd] at *; grind)
  · first | exact w.shut | (have := w.shut; have := w.gave; simp only [keyed, stage, upd] at *; grind)
  · first | exact w.ended | (simp only [keyed, stage, upd] at *; grind)
  · first | exact (PartySlotGrow.refl h).m1 | (simp only [keyed, stage, upd] at *; grind)
  · first | exact (PartySlotGrow.refl h).sum | (simp only [keyed, stage, upd] at *; grind)
  · first | exact (PartySlotGrow.refl h).ent | (simp only [keyed, stage, upd] at *; grind)
  · first | exact (PartySlotGrow.refl h).m3 | (simp only [keyed, stage, upd] at *; grind)
  · first | exact (PartySlotGrow.refl h).z | (simp only [keyed, stage, upd] at *; grind)
  · first | exact (PartySlotGrow.refl h).flags | (simp only [keyed, stage, upd] at *; grind)
  · first | exact (PartySlotGrow.refl h).marks | (have := w.gave; simp only [keyed, stage, upd] at *; grind)
theorem tw_echo (w : PartySlotWf s D i h) (c : k < 2) (e : h.opn = 3 + k) : Ok s D i h { h with opn := 0, said := upd h.said (1 + k) h.gave } := by
  have a1 := w.chain; have a2 := w.opn; have a3 := w.last; have a4 := w.ended
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, w.lk⟩, ?_, ?_, ?_, ?_, List.prefix_refl _, ?_, ?_, ?_⟩
  · first | exact w.chain | (simp only [keyed, stage, upd] at *; grind)
  · first | exact w.deep | (have := w.deep; simp only [keyed, stage, upd] at *; grind)
  · first | exact w.keys | (have := w.keys; simp only [keyed, stage, upd] at *; grind)
  · first | exact w.z | (have := w.z; simp only [keyed, stage, upd] at *; grind)
  · first | exact w.opn | (simp only [keyed, stage, upd] at *; grind)
  · first | exact w.last | (simp only [keyed, stage, upd] at *; grind)
  · first | exact w.gave | (have := w.gave; simp only [keyed, stage, upd] at *; grind)
  · first | exact w.marks | (have := w.marks; have := w.gave; simp only [keyed, stage, upd] at *; grind)
  · first | exact w.said | (have := w.said; have := w.gave; simp only [keyed, stage, upd] at *; grind)
  · first | exact w.shut | (have := w.shut; have := w.gave; simp only [keyed, stage, upd] at *; grind)
  · first | exact w.ended | (simp only [keyed, stage, upd] at *; grind)
  · first | exact (PartySlotGrow.refl h).m1 | (simp only [keyed, stage, upd] at *; grind)
  · first | exact (PartySlotGrow.refl h).sum | (simp only [keyed, stage, upd] at *; grind)
  · first | exact (PartySlotGrow.refl h).ent | (simp only [keyed, stage, upd] at *; grind)
  · first | exact (PartySlotGrow.refl h).m3 | (simp only [keyed, stage, upd] at *; grind)
  · first | exact (PartySlotGrow.refl h).z | (simp only [keyed, stage, upd] at *; grind)
  · first | exact (PartySlotGrow.refl h).flags | (simp only [keyed, stage, upd] at *; grind)
  · first | exact (PartySlotGrow.refl h).marks | (have := w.gave; simp only [keyed, stage, upd] at *; grind)
theorem tw_late (w : PartySlotWf s D i h) : Ok s D i h { h with opn := 0, late := true, ended := h.ended || decide (h.opn = 1) } := by
  have a1 := w.chain; have a2 := w.opn; have a3 := w.last; have a4 := w.ended
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, w.lk⟩, ?_, ?_, ?_, ?_, List.prefix_refl _, ?_, ?_, ?_⟩
  · first | exact w.chain | (simp only [keyed, stage, upd] at *; grind)
  · first | exact w.deep | (have := w.deep; simp only [keyed, stage, upd] at *; grind)
  · first | exact w.keys | (have := w.keys; simp only [keyed, stage, upd] at *; grind)
  · first | exact w.z | (have := w.z; simp only [keyed, stage, upd] at *; grind)
  · first | exact w.opn | (simp only [keyed, stage, upd] at *; grind)
  · first | exact w.last | (simp only [keyed, stage, upd] at *; grind)
  · first | exact w.gave | (have := w.gave; simp only [keyed, stage, upd] at *; grind)
  · first | exact w.marks | (have := w.marks; have := w.gave; simp only [keyed, stage, upd] at *; grind)
  · first | exact w.said | (have := w.said; have := w.gave; simp only [keyed, stage, upd] at *; grind)
  · first | exact w.shut | (have := w.shut; have := w.gave; simp only [keyed, stage, upd] at *; grind)
  · first | exact w.ended | (simp only [keyed, stage, upd] at *; grind)
  · first | exact (PartySlotGrow.refl h).m1 | (simp only [keyed, stage, upd] at *; grind)
  · first | exact (PartySlotGrow.refl h).sum | (simp only [keyed, stage, upd] at *; grind)
  · first | exact (PartySlotGrow.refl h).ent | (simp only [keyed, stage, upd] at *; grind)
  · first | exact (PartySlotGrow.refl h).m3 | (simp only [keyed, stage, upd] at *; grind)
  · first | exact (PartySlotGrow.refl h).z | (simp only [keyed, stage, upd] at *; grind)
  · first | exact (PartySlotGrow.refl h).flags | (simp only [keyed, stage, upd] at *; grind)
  · first | exact (PartySlotGrow.refl h).marks | (have := w.gave; simp only [keyed, stage, upd] at *; grind)
theorem tw_first (w : PartySlotWf s D i h) (e : h.opn = 1) : Ok s D i h { h with opn := 0, m1 := some a } := by
  have a1 := w.chain; have a2 := w.opn; have a3 := w.last; have a4 := w.ended
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, w.lk⟩, ?_, ?_, ?_, ?_, List.prefix_refl _, ?_, ?_, ?_⟩
  · first | exact w.chain | (simp only [keyed, stage, upd] at *; grind)
  · first | exact w.deep | (have := w.deep; simp only [keyed, stage, upd] at *; grind)
  · first | exact w.keys | (have := w.keys; simp only [keyed, stage, upd] at *; grind)
  · first | exact w.z | (have := w.z; simp only [keyed, stage, upd] at *; grind)
  · first | exact w.opn | (simp only [keyed, stage, upd] at *; grind)
  · first | exact w.last | (simp only [keyed, stage, upd] at *; grind)
  · first | exact w.gave | (have := w.gave; simp only [keyed, stage, upd] at *; grind)
  · first | exact w.marks | (have := w.marks; have := w.gave; simp only [keyed, stage, upd] at *; grind)
  · first | exact w.said | (have := w.said; have := w.gave; simp only [keyed, stage, upd] at *; grind)
  · first | exact w.shut | (have := w.shut; have := w.gave; simp only [keyed, stage, upd] at *; grind)
  · first | exact w.ended | (simp only [keyed, stage, upd] at *; grind)
  · first | exact (PartySlotGrow.refl h).m1 | (simp only [keyed, stage, upd] at *; grind)
  · first | exact (PartySlotGrow.refl h).sum | (simp only [keyed, stage, upd] at *; grind)
  · first | exact (PartySlotGrow.refl h).ent | (simp only [keyed, stage, upd] at *; grind)
  · first | exact (PartySlotGrow.refl h).m3 | (simp only [keyed, stage, upd] at *; grind)
  · first | exact (PartySlotGrow.refl h).z | (simp only [keyed, stage, upd] at *; grind)
  · first | exact (PartySlotGrow.refl h).flags | (simp only [keyed, stage, upd] at *; grind)
  · first | exact (PartySlotGrow.refl h).marks | (have := w.gave; simp only [keyed, stage, upd] at *; grind)
theorem tw_deny (w : PartySlotWf s D i h) (e : h.opn = 2) (p : Place → Bool) :
    Ok s D i h { h with said := upd h.said 0 fun j => h.said 0 j || (h.gave j && p j) } := by
  have a1 := w.chain; have a2 := w.opn; have a3 := w.last; have a4 := w.ended
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, w.lk⟩, ?_, ?_, ?_, ?_, List.prefix_refl _, ?_, ?_, ?_⟩
  · first | exact w.chain | (simp only [keyed, stage, upd] at *; grind)
  · first | exact w.deep | (have := w.deep; simp only [keyed, stage, upd] at *; grind)
  · first | exact w.keys | (have := w.keys; simp only [keyed, stage, upd] at *; grind)
  · first | exact w.z | (have := w.z; simp only [keyed, stage, upd] at *; grind)
  · first | exact w.opn | (simp only [keyed, stage, upd] at *; grind)
  · first | exact w.last | (simp only [keyed, stage, upd] at *; grind)
  · first | exact w.gave | (have := w.gave; simp only [keyed, stage, upd] at *; grind)
  · first | exact w.marks | (have := w.marks; have := w.gave; simp only [keyed, stage, upd] at *; grind)
  · first | exact w.said | (have := w.said; have := w.gave; simp only [keyed, stage, upd] at *; grind)
  · first | exact w.shut | (have := w.shut; have := w.gave; simp only [keyed, stage, upd] at *; grind)
  · first | exact w.ended | (simp only [keyed, stage, upd] at *; grind)
  · first | exact (PartySlotGrow.refl h).m1 | (simp only [keyed, stage, upd] at *; grind)
  · first | exact (PartySlotGrow.refl h).sum | (simp only [keyed, stage, upd] at *; grind)
  · first | exact (PartySlotGrow.refl h).ent | (simp only [keyed, stage, upd] at *; grind)
  · first | exact (PartySlotGrow.refl h).m3 | (simp only [keyed, stage, upd] at *; grind)
  · first | exact (PartySlotGrow.refl h).z | (simp only [keyed, stage, upd] at *; grind)
  · first | exact (PartySlotGrow.refl h).flags | (simp only [keyed, stage, upd] at *; grind)
  · first | exact (PartySlotGrow.refl h).marks | (have := w.gave; simp only [keyed, stage, upd] at *; grind)
theorem tw_two (w : PartySlotWf s D i h) (e : h.opn = 2) (c : h.sum = none → ¬ s.Wide i fun u => h.gave u = true ∧ h.said 0 u = false) :
    Ok s D i h { h with opn := 0 } := by
  have a1 := w.chain; have a2 := w.opn; have a3 := w.last; have a4 := w.ended
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, w.lk⟩, ?_, ?_, ?_, ?_, List.prefix_refl _, ?_, ?_, ?_⟩
  · first | exact w.chain | (simp only [keyed, stage, upd] at *; grind)
  · first | exact w.deep | (have := w.deep; simp only [keyed, stage, upd] at *; grind)
  · first | exact w.keys | (have := w.keys; simp only [keyed, stage, upd] at *; grind)
  · first | exact w.z | (have := w.z; simp only [keyed, stage, upd] at *; grind)
  · first | exact w.opn | (simp only [keyed, stage, upd] at *; grind)
  · first | exact w.last | (simp only [keyed, stage, upd] at *; grind)
  · first | exact w.gave | (have := w.gave; simp only [keyed, stage, upd] at *; grind)
  · first | exact w.marks | (have := w.marks; have := w.gave; simp only [keyed, stage, upd] at *; grind)
  · first | exact w.said | (have := w.said; have := w.gave; simp only [keyed, stage, upd] at *; grind)
  · first | exact w.shut | (have := w.shut; have := w.gave; simp only [keyed, stage, upd] at *; grind)
  · first | exact w.ended | (simp only [keyed, stage, upd] at *; grind)
  · first | exact (PartySlotGrow.refl h).m1 | (simp only [keyed, stage, upd] at *; grind)
  · first | exact (PartySlotGrow.refl h).sum | (simp only [keyed, stage, upd] at *; grind)
  · first | exact (PartySlotGrow.refl h).ent | (simp only [keyed, stage, upd] at *; grind)
  · first | exact (PartySlotGrow.refl h).m3 | (simp only [keyed, stage, upd] at *; grind)
  · first | exact (PartySlotGrow.refl h).z | (simp only [keyed, stage, upd] at *; grind)
  · first | exact (PartySlotGrow.refl h).flags | (simp only [keyed, stage, upd] at *; grind)
  · first | exact (PartySlotGrow.refl h).marks | (have := w.gave; simp only [keyed, stage, upd] at *; grind)
theorem tw_three {x t} (w : PartySlotWf s D i h) (e : h.opn = 3) : Ok s D i h { h with opn := 0, ent := upd h.ent 1 (some x), tags := upd h.tags 1 t } := by
  have a1 := w.chain; have a2 := w.opn; have a3 := w.last; have a4 := w.ended
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, w.lk⟩, ?_, ?_, ?_, ?_, List.prefix_refl _, ?_, ?_, ?_⟩
  · first | exact w.chain | (simp only [keyed, stage, upd] at *; grind)
  · first | exact w.deep | (have := w.deep; simp only [keyed, stage, upd] at *; grind)
  · first | exact w.keys | (have := w.keys; simp only [keyed, stage, upd] at *; grind)
  · first | exact w.z | (have := w.z; simp only [keyed, stage, upd] at *; grind)
  · first | exact w.opn | (simp only [keyed, stage, upd] at *; grind)
  · first | exact w.last | (simp only [keyed, stage, upd] at *; grind)
  · first | exact w.gave | (have := w.gave; simp only [keyed, stage, upd] at *; grind)
  · first | exact w.marks | (have := w.marks; have := w.gave; simp only [keyed, stage, upd] at *; grind)
  · first | exact w.said | (have := w.said; have := w.gave; simp only [keyed, stage, upd] at *; grind)
  · first | exact w.shut | (have := w.shut; have := w.gave; simp only [keyed, stage, upd] at *; grind)
  · first | exact w.ended | (simp only [keyed, stage, upd] at *; grind)
  · first | exact (PartySlotGrow.refl h).m1 | (simp only [keyed, stage, upd] at *; grind)
  · first | exact (PartySlotGrow.refl h).sum | (simp only [keyed, stage, upd] at *; grind)
  · first | exact (PartySlotGrow.refl h).ent | (simp only [keyed, stage, upd] at *; grind)
  · first | exact (PartySlotGrow.refl h).m3 | (simp only [keyed, stage, upd] at *; grind)
  · first | exact (PartySlotGrow.refl h).z | (simp only [keyed, stage, upd] at *; grind)
  · first | exact (PartySlotGrow.refl h).flags | (simp only [keyed, stage, upd] at *; grind)
  · first | exact (PartySlotGrow.refl h).marks | (have := w.gave; simp only [keyed, stage, upd] at *; grind)
theorem tw_four {x} (w : PartySlotWf s D i h) (e : h.opn = 4) : Ok s D i h { h with opn := 0, ent := upd h.ent 2 (some x), m3 := a } := by
  have a1 := w.chain; have a2 := w.opn; have a3 := w.last; have a4 := w.ended
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, w.lk⟩, ?_, ?_, ?_, ?_, List.prefix_refl _, ?_, ?_, ?_⟩
  · first | exact w.chain | (simp only [keyed, stage, upd] at *; grind)
  · first | exact w.deep | (have := w.deep; simp only [keyed, stage, upd] at *; grind)
  · first | exact w.keys | (have := w.keys; simp only [keyed, stage, upd] at *; grind)
  · first | exact w.z | (have := w.z; simp only [keyed, stage, upd] at *; grind)
  · first | exact w.opn | (simp only [keyed, stage, upd] at *; grind)
  · first | exact w.last | (simp only [keyed, stage, upd] at *; grind)
  · first | exact w.gave | (have := w.gave; simp only [keyed, stage, upd] at *; grind)
  · first | exact w.marks | (have := w.marks; have := w.gave; simp only [keyed, stage, upd] at *; grind)
  · first | exact w.said | (have := w.said; have := w.gave; simp only [keyed, stage, upd] at *; grind)
  · first | exact w.shut | (have := w.shut; have := w.gave; simp only [keyed, stage, upd] at *; grind)
  · first | exact w.ended | (simp only [keyed, stage, upd] at *; grind)
  · first | exact (PartySlotGrow.refl h).m1 | (simp only [keyed, stage, upd] at *; grind)
  · first | exact (PartySlotGrow.refl h).sum | (simp only [keyed, stage, upd] at *; grind)
  · first | exact (PartySlotGrow.refl h).ent | (simp only [keyed, stage, upd] at *; grind)
  · first | exact (PartySlotGrow.refl h).m3 | (simp only [keyed, stage, upd] at *; grind)
  · first | exact (PartySlotGrow.refl h).z | (simp only [keyed, stage, upd] at *; grind)
  · first | exact (PartySlotGrow.refl h).flags | (simp only [keyed, stage, upd] at *; grind)
  · first | exact (PartySlotGrow.refl h).marks | (have := w.gave; simp only [keyed, stage, upd] at *; grind)
theorem tw_five (w : PartySlotWf s D i h) (e : h.opn = 5) (t : Place → Bytes) : Ok s D i h { h with
    opn := 0
    pass := upd h.pass h.chk fun u => h.pass h.chk u || (h.gave u && decide (t u = zeros 32))
    said := upd h.said (3 + h.chk) fun u => h.said (3 + h.chk) u || (h.gave u && decide (t u ≠ zeros 32))
    tick := upd h.tick h.chk fun u => if h.gave u then t u else h.tick h.chk u } := by
  have a1 := w.chain; have a2 := w.opn; have a3 := w.last; have a4 := w.ended
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, w.lk⟩, ?_, ?_, ?_, ?_, List.prefix_refl _, ?_, ?_, ?_⟩
  · first | exact w.chain | (simp only [keyed, stage, upd] at *; grind)
  · first | exact w.deep | (have := w.deep; simp only [keyed, stage, upd] at *; grind)
  · first | exact w.keys | (have := w.keys; simp only [keyed, stage, upd] at *; grind)
  · first | exact w.z | (have := w.z; simp only [keyed, stage, upd] at *; grind)
  · first | exact w.opn | (simp only [keyed, stage, upd] at *; grind)
  · first | exact w.last | (simp only [keyed, stage, upd] at *; grind)
  · first | exact w.gave | (have := w.gave; simp only [keyed, stage, upd] at *; grind)
  · intro j u
    have m := w.marks j u; have g := w.gave u
    dsimp only
    by_cases q : j = h.chk
    · subst q; rw [th_upd, th_upd]; grind
    · rw [th_off _ _ q, th_off _ _ (by omega)]; exact m
  · first | exact w.said | (have := w.said; have := w.gave; simp only [keyed, stage, upd] at *; grind)
  · first | exact w.shut | (have := w.shut; have := w.gave; simp only [keyed, stage, upd] at *; grind)
  · first | exact w.ended | (simp only [keyed, stage, upd] at *; grind)
  · first | exact (PartySlotGrow.refl h).m1 | (simp only [keyed, stage, upd] at *; grind)
  · first | exact (PartySlotGrow.refl h).sum | (simp only [keyed, stage, upd] at *; grind)
  · first | exact (PartySlotGrow.refl h).ent | (simp only [keyed, stage, upd] at *; grind)
  · first | exact (PartySlotGrow.refl h).m3 | (simp only [keyed, stage, upd] at *; grind)
  · first | exact (PartySlotGrow.refl h).z | (simp only [keyed, stage, upd] at *; grind)
  · first | exact (PartySlotGrow.refl h).flags | (simp only [keyed, stage, upd] at *; grind)
  · intro j u
    have g := w.gave u
    dsimp only
    rw [th_off h.said (z := 0) _ (by omega)]
    by_cases q : j = h.chk
    · subst q; rw [th_upd, th_upd, th_upd]; grind
    · rw [th_off _ _ q, th_off _ _ q, th_off _ _ (by omega)]; exact ⟨id, id, fun x => ⟨x, rfl⟩⟩
theorem tw_six {x} (w : PartySlotWf s D i h) (e : h.opn = 6) : Ok s D i h { h with opn := 0, z := some x } := by
  have a1 := w.chain; have a2 := w.opn; have a3 := w.last; have a4 := w.ended
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, w.lk⟩, ?_, ?_, ?_, ?_, List.prefix_refl _, ?_, ?_, ?_⟩
  · first | exact w.chain | (simp only [keyed, stage, upd] at *; grind)
  · first | exact w.deep | (have := w.deep; simp only [keyed, stage, upd] at *; grind)
  · first | exact w.keys | (have := w.keys; simp only [keyed, stage, upd] at *; grind)
  · first | exact w.z | (have := w.z; simp only [keyed, stage, upd] at *; grind)
  · first | exact w.opn | (simp only [keyed, stage, upd] at *; grind)
  · first | exact w.last | (simp only [keyed, stage, upd] at *; grind)
  · first | exact w.gave | (have := w.gave; simp only [keyed, stage, upd] at *; grind)
  · first | exact w.marks | (have := w.marks; have := w.gave; simp only [keyed, stage, upd] at *; grind)
  · first | exact w.said | (have := w.said; have := w.gave; simp only [keyed, stage, upd] at *; grind)
  · first | exact w.shut | (have := w.shut; have := w.gave; simp only [keyed, stage, upd] at *; grind)
  · first | exact w.ended | (simp only [keyed, stage, upd] at *; grind)
  · first | exact (PartySlotGrow.refl h).m1 | (simp only [keyed, stage, upd] at *; grind)
  · first | exact (PartySlotGrow.refl h).sum | (simp only [keyed, stage, upd] at *; grind)
  · first | exact (PartySlotGrow.refl h).ent | (simp only [keyed, stage, upd] at *; grind)
  · first | exact (PartySlotGrow.refl h).m3 | (simp only [keyed, stage, upd] at *; grind)
  · first | exact (PartySlotGrow.refl h).z | (simp only [keyed, stage, upd] at *; grind)
  · first | exact (PartySlotGrow.refl h).flags | (simp only [keyed, stage, upd] at *; grind)
  · first | exact (PartySlotGrow.refl h).marks | (have := w.gave; simp only [keyed, stage, upd] at *; grind)
end Threshold.Moulin.Out
