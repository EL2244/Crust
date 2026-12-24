import Coordinator.DThink
import Coordinator.DTake0
/-! An answer keeps the shape of the coordinator's record. -/
namespace Threshold.Moulin.Out
open E2E hiding Head PartySlot
open MM hiding upd
open E2E.RO Fields Spec Classical
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable {o : Ops} {s : Sheet} {V : Tru} {D D' D'' : PhaseCoord} {i u : Place} {h h' h'' : PartySlot} {j k : Nat} {a : Bytes}

/-- The state of the process that the record of a party shows. -/
def rank (h : PartySlot) : Nat := if h.m1 = none then 0 else if h.ent 1 = none then 1 else if h.ent 2 = none then 2 else 3
/-- An empty answer to a reply left fewer than 2f true tags. -/
def Few (s : Sheet) (V : Tru) (D : PhaseCoord) (i : Place) : Prop := ∀ k, k < 2 → (k = 0 → V.L ≠ none) →
  ((s.peers i).filter fun u => (D.partySlot i).said (1 + k) u = true ∧ etag s D k u i = V.et k u i).length < 2 * s.f
theorem take_off (c : D.over = true ∨ i ∉ s.S ∨ (D.partySlot i).opn = 0 ∨ (D.partySlot i).named = true) : take o s D i a = D := if_pos c
theorem tw_unlock {x : Bytes} (e : unlock o s { h with opn := 0 } i x = some h') : ∃ y, unlock o s h i x = some y ∧ h' = { y with opn := 0 } := by
  unfold unlock at e ⊢
  dsimp only at e ⊢
  split at e
  · cases e
  · next c =>
    rw [if_neg c, ← Option.some.inj e]
    split <;> exact ⟨_, rfl, rfl⟩
theorem tw_unsealed (w : PartySlotWf s D i h) (e : h.opn = 2) : Ok s D i h (unsealed o s D { h with opn := 0 } i a) := by
  have d := tw_deny w e fun j => decide (j ∉ inMask a 0)
  have two := fun c => tw_two d.1 e c
  unfold unsealed
  dsimp only
  split
  · exact tw_name w
  next c =>
  have c := Classical.not_not.1 c
  split
  · next l =>
    have t := two fun _ y => by
      have z := c.2.2.2 (y.mono fun u _ m => by
        have m2 : (h.said 0 u || (h.gave u && decide (u ∉ inMask a 0))) = false := m.2
        have m1 : h.gave u = true := m.1
        simpa [m1] using (Bool.or_eq_false_iff.1 m2).2)
      omega
    exact ⟨t.1, d.2.trans t.2⟩
  split
  · exact tw_name w
  split
  · next y q =>
    split
    · have t := two fun z => nomatch q.symm.trans z
      exact ⟨t.1, d.2.trans t.2⟩
    · exact tw_name w
  · next q =>
    generalize hx : unlock o s _ i (a.drop 16) = x
    cases x with
    | none => exact tw_name w
    | some x =>
      obtain ⟨y, y1, rfl⟩ := tw_unlock (h := { h with said := upd h.said 0 fun j => h.said 0 j || (h.gave j && decide (j ∉ inMask a 0)) }) hx
      obtain ⟨b1, b2, b3, b4, -⟩ := unlock_wf d.1 q (w.last.2.2.1 ((w.opn.2.2.2.1 (by omega) (by omega)).trans e)) y1
      have t := tw_two b1 ((congrArg (·.1) b3).trans e) fun z => nomatch b4.symm.trans z
      exact ⟨t.1, (d.2.trans b2).trans t.2⟩
theorem tw_answer (w : PartySlotWf s D i h) (e : h.opn ≠ 0) : Ok s D i h (answer o s D { h with opn := 0 } i h.opn a) := by
  have nm := tw_name w
  unfold answer
  dsimp only
  split
  · split
    · next c =>
      rcases c with c | c <;> rw [c]
      · exact tw_echo (k := 0) w (by omega) c
      · exact tw_echo (k := 1) w (by omega) c
    · exact tw_late w
  split
  · next c => split; exact tw_first w c; exact nm
  split
  · next c => exact tw_unsealed w c
  split
  · next c => split; (split; exact tw_three w c; exact nm); exact nm
  split
  · next c => split; (split; exact tw_four w c; exact nm); exact nm
  split
  · next c => split; exact nm; exact tw_five w c _
  split
  · rcases content_cases (o := o) (D := D) (h := { h with opn := 0 }) a with ⟨z, y⟩ | y <;> rw [y]
    · exact tw_six w (by have := w.opn.1; omega)
    · exact nm
  · exact nm
theorem take_wf (w : Wf o s D) : Wf o s (take o s D i a) ∧ Grow D (take o s D i a) := by
  unfold take
  dsimp only
  split
  · exact ⟨w, .refl _⟩
  · next c =>
    have t := tw_answer (o := o) (a := a) (w.partySlot i (Classical.byContradiction fun y => c (.inr (.inl y)))) fun y => c (.inr (.inr (.inl y)))
    exact w.put t.1 t.2
def PartySlot.fix (h : PartySlot) := (h.opn, h.out, h.last, h.lk, h.chk, h.sent, h.gave, h.keys)
theorem tw_fix : (answer o s D h i k a).fix = h.fix ∧ ((answer o s D h i k a).ended = h.ended ∨ k = 1 ∧ a = []) := by
  have un : (unsealed o s D h i a).fix = h.fix ∧ (unsealed o s D h i a).ended = h.ended := by
    unfold unsealed
    dsimp only
    repeat' split
    all_goals try exact ⟨rfl, rfl⟩
    generalize hx : unlock o s _ i (a.drop 16) = x
    cases x with
    | none => exact ⟨rfl, rfl⟩
    | some x => rcases unlock_cases hx with ⟨_, _, rfl⟩ | rfl <;> exact ⟨rfl, rfl⟩
  have co : (content o D h a).fix = h.fix ∧ (content o D h a).ended = h.ended := by
    rcases content_cases (o := o) (D := D) (h := h) a with ⟨z, y⟩ | y <;> rw [y] <;> exact ⟨rfl, rfl⟩
  unfold answer
  dsimp only
  generalize unsealed o s D h i a = x at un
  generalize content o D h a = y at co
  split
  · next c =>
    split
    · exact ⟨rfl, .inl rfl⟩
    · exact ⟨rfl, if q : k = 1 then .inr ⟨q, c⟩ else .inl (by simp [q])⟩
  repeat' split
  all_goals first | exact ⟨rfl, .inl rfl⟩ | exact ⟨un.1, .inl un.2⟩ | exact ⟨co.1, .inl co.2⟩
theorem tw_put : D.put i (D.partySlot i) = D := by
  have : upd D.partySlot i (D.partySlot i) = D.partySlot := funext fun u => by unfold upd; split; (next e => rw [e]); rfl
  unfold PhaseCoord.put; rw [this]
/-- Only the record of i changes, and there neither the last call nor the keys. -/
theorem take_eq : ∃ h', take o s D i a = D.put i h' ∧ let h := D.partySlot i
    (h'.out, h'.last, h'.lk, h'.chk, h'.sent, h'.gave, h'.keys) = (h.out, h.last, h.lk, h.chk, h.sent, h.gave, h.keys) ∧
    (h' = h ∨ h'.opn = 0 ∧ (h'.ended = h.ended ∨ h.opn = 1 ∧ a = [])) ∧ (D.over = false → i ∈ s.S → h.named = false → h'.opn = 0) := by
  unfold take
  dsimp only
  split
  · next c =>
    refine ⟨_, tw_put.symm, rfl, .inl rfl, fun x y z => ?_⟩
    rcases c with c | c | c | c
    · rw [x] at c; cases c
    · exact absurd y c
    · exact c
    · rw [z] at c; cases c
  · have t := tw_fix (o := o) (s := s) (D := D) (h := { D.partySlot i with opn := 0 }) (i := i) (k := (D.partySlot i).opn) (a := a)
    have z := congrArg (·.1) t.1
    exact ⟨_, rfl, congrArg (·.2) t.1, .inr ⟨z, t.2⟩, fun _ _ _ => z⟩
theorem take_nil : rank ((take o s D i []).partySlot i) = rank (D.partySlot i) ∧
    (D.over = false → i ∈ s.S → (D.partySlot i).named = false → (D.partySlot i).opn = 1 → ((take o s D i []).partySlot i).ended = true) := by
  unfold take
  dsimp only
  split
  · next c =>
    refine ⟨rfl, fun x y z v => ?_⟩
    rcases c with c | c | c | c
    · rw [x] at c; cases c
    · exact absurd y c
    · omega
    · rw [z] at c; cases c
  · rw [put_self, answer, if_pos rfl]
    split
    · exact ⟨rfl, fun _ _ _ v => by omega⟩
    · exact ⟨rfl, fun _ _ _ v => by simp [v]⟩
end Threshold.Moulin.Out
