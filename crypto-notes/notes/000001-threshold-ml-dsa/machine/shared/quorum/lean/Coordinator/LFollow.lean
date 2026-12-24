import Coordinator.LFollowB
/-! The coordinator's record follows the process. -/
namespace Threshold.Moulin.Out.L
open E2E hiding Head PartySlot
open MM hiding upd
open E2E.RO Fields Spec Lang Classical
variable {o : Ops} {c : Lot} {B B' : Ledger} {P : SP} {x y : Bytes} {f : File}

theorem fo_begin (h : Follows o c B P) (a : B.round = 1) (msg : Bytes) : let r := call o c.U P .first y msg
    r = refuse P ∨ r.2.2 = none ∧ ∃ B', note o c B y = some B' ∧ Follows o c B' r.2.1 := by
  obtain ⟨eR, -, hb, -⟩ := h.facts
  refine (fo_first (o := o) (y := y) h.inv h.live.1 (h.round.2.2.1.1 a) hb msg).imp_right fun ⟨l, n, z, q1, q2, q3, q4, q5, q6, _⟩ => ⟨z, ?_⟩
  obtain ⟨-, k2, k3, k4, k5, -⟩ := call_keeps (o := o) h.inv .first y msg
  have nd : c.R.places.Nodup := h.task.2.2.2.2.imp fun h => Fin.ne_of_lt h
  have me := List.idxOf_lt_length_of_mem (eR ▸ h.inv.me.1)
  rw [eR] at l n q1 q2
  rw [fo_pos nd fun k => yAt y (64 * k), h.task.1, h.task.2.1] at q1 q2
  unfold note
  dsimp only
  rw [if_pos a, if_neg (not_not.2 l)]
  refine ⟨_, rfl, ⟨k2.trans h.task.1, k3.trans h.task.2.1, h.task.2.2⟩, sinv_call h.inv .., ⟨q5, k4 ▸ q6⟩,
    ⟨q3, by dsimp only; decide, ⟨nofun, fun z => by rw [q1] at z; cases z⟩, fun _ z => by rw [q4] at z; cases z⟩, fun _ => ⟨q1, q2.trans (upd_at B.ths 2 _).symm, ?_⟩,
    fun _ _ _ _ => ⟨fun z => absurd z (by dsimp only; decide), nofun⟩⟩
  rw [k4, k5, ← n, Lot.nonce]
  simp [tab, List.getD_eq_getElem?_getD, me]
theorem fo_dies {r : Spec.Res} (d : Dies P r) : ¬ (1 < (outOf r.1).length ∨ r.2.1.dead = false ∧ r.2.1.cs ≠ P.cs) := by
  rintro (l | ⟨a, b⟩)
  · rcases d.1 with e | ⟨j, e⟩ <;> rw [e] at l <;> exact absurd l (by simp [outOf])
  · rcases d.2.2 with e | ⟨_, e, -⟩ <;> rw [e] at b <;> exact b rfl
/-- A message or a complaint shows that the reply was read, and so is its record. -/
theorem follows_call (h : Follows o c B P) (n : Noted c (B.round - 1) y x) (_ : IsBytes x) :
    let r := call o c.U P (entryAt (B.round - 1)) y []
    r.2.2 = none ∧ (outOf r.1 ≠ [] → ∃ B', note o c B x = some B') ∧
      (1 < (outOf r.1).length ∨ r.2.1.dead = false ∧ r.2.1.cs ≠ P.cs → ∃ B', note o c B x = some B' ∧ Follows o c B' r.2.1) := by
  have := h.round.2.1
  unfold entryAt
  by_cases a : B.round = 1
  · rw [if_pos (by omega)]
    rw [Noted, if_pos (by omega)] at n
    subst n
    rcases fo_begin (y := x) h a [] with e | ⟨z, B', e, k⟩
    · dsimp only at e ⊢
      rw [e]; exact ⟨rfl, fun z => absurd rfl z, fun z => absurd z (fo_dies (dies_refuse P none))⟩
    · exact ⟨z, fun _ => ⟨B', e⟩, fun _ => ⟨B', e, k⟩⟩
  · rw [if_neg (by omega)]
    rcases fo_step (y := y) (x := x) h (by omega) [] with e | ⟨z, -, k⟩
    · dsimp only at e ⊢
      rw [e]; exact ⟨rfl, fun z => absurd rfl z, fun z => z.elim (fun z => absurd z (Nat.not_lt_zero _)) fun z => absurd rfl z.2⟩
    · obtain ⟨B', e, k⟩ := k n
      exact ⟨z, fun _ => ⟨B', e⟩, fun l => ⟨B', e, k.resolve_left fun d => fo_dies d l⟩⟩
theorem keeps_call (h : Follows o c B P) (k : Keeps o c P f) : let r := call o c.U P (entryAt (B.round - 1)) y []
    1 < (outOf r.1).length → Keeps o c r.2.1 f ∧ r.2.1.i = P.i ∧ (2 ≤ B.round → r.2.1.seeds = P.seeds ∧ r.2.1.rk = P.rk) := by
  have := h.round.2.1
  obtain ⟨eR, -, hb, -, pk, -⟩ := h.facts
  obtain ⟨-, -, -, k4, -, -, -, k8, -⟩ := call_keeps (o := o) h.inv (entryAt (B.round - 1)) y []
  unfold entryAt at *
  intro r l
  by_cases a : B.round = 1
  · have er : r = call o c.U P .first y [] := by simp only [r, a, if_true]
    rcases fo_first (o := o) (y := y) h.inv h.live.1 (h.round.2.2.1.1 a) hb [] with e | ⟨-, -, -, q1, -, -, -, -, -, q2, q3, q4, q5, q6, q7⟩
    · exact absurd (.inl l) (fo_dies (by rw [er, e]; exact dies_refuse P none))
    rw [← er] at q1 q2 q3 q4 q5 q6 q7
    have z := k.om.2.2 (by rw [h.round.1]; omega)
    refine ⟨⟨by rw [q2, k4]; exact k.pk, by rw [q3, z]; exact ⟨rfl, rfl, fun _ => rfl⟩, fun rid e => ?_⟩, k4, fun _ => by omega⟩
    cases q1.symm.trans e
    rw [k4, q2, q4, q5, q7, eR]
    refine ⟨by rw [partners, if_pos (.inr pk)], fun u m => ?_, rfl⟩
    obtain ⟨s, t, rfl, e⟩ := q6 u m
    exact ⟨(JPf.length_take' ..).trans e, JPf.take_bytes _ _⟩
  · have n : ¬ B.round - 1 = 0 := by omega
    have er : r = call o c.U P .step y [] := by simp only [r, n, if_false]
    rcases fo_step (y := y) (x := []) h (by omega) [] with e | ⟨-, d | ⟨⟨⟨q1, q2, q3, q4⟩, q5, -, q6⟩, q7⟩, -⟩
    · rw [er, e] at l; exact absurd l (Nat.not_lt_zero _)
    · exact absurd (.inl l) (fo_dies (er ▸ d))
    rw [← er] at q1 q2 q3 q4 q5 q6 q7
    refine ⟨⟨by rw [q1, k4]; exact k.pk, ?_, fun rid e => ?_⟩, k4, fun _ => ⟨q3, q2⟩⟩
    · rcases q6 with e | ⟨_, e⟩ <;> rw [e]
      · exact ⟨k.om.1, k.om.2.1, fun _ => by omega⟩
      · exact ⟨rfl, rfl, fun _ => by omega⟩
    · rw [k4, q1, q2, q3, q4, q5]
      exact k.run rid ((k8 (by rw [if_neg n]; nofun)).symm.trans e)
end Threshold.Moulin.Out.L
