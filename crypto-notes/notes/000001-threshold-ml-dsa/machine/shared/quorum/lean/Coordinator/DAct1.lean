import Coordinator.DBase
/-! The deadline of a wave. -/
namespace Threshold.Moulin.Out
open E2E hiding Head PartySlot
open MM hiding upd
open E2E.RO Fields Spec Classical
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable {o : Ops} {s : Sheet} {hon : Place → Prop} {V : Tru} {D D' D'' : PhaseCoord} {i u : Place} {h h' h'' : PartySlot} {X : List Place}
  {j k : Nat} {a : Bytes} {late : Bool}

theorem next_eq : next o s D late = if D.over then D else act s (mark s (think o s D) late) late := by
  unfold next
  split
  · rfl
  generalize think o s D = E
  by_cases c : Stop s E
  · rw [show mark s E late = E from if_neg fun x => x.1 c]; exact (if_pos c).trans (if_pos (.inl c)).symm
  have e : mark s E late = if late then overdue s E else E := by unfold mark; cases late <;> simp [c]
  have c' : ¬ Stop s (mark s E late) := by rw [e]; cases late <;> exact c
  rw [act]
  refine (if_neg c).trans ?_
  rw [← e]
  by_cases n : 9 ≤ (mark s E late).lates
  · exact (if_pos n).trans (if_pos (.inr n)).symm
  · exact (if_neg n).trans (if_neg fun x => x.elim c' n).symm
/-- The fields that are judged true. -/
def ActSame (h h' : PartySlot) : Prop := h'.named = h.named ∧ h'.m1 = h.m1 ∧ h'.sum = h.sum ∧ h'.ent = h.ent ∧ h'.tags = h.tags ∧ h'.m3 = h.m3 ∧
  h'.keys = h.keys ∧ h'.z = h.z ∧ h'.said = h.said ∧ h'.pass = h.pass ∧ h'.tick = h.tick ∧ (h.ent 2 ≠ none → h'.lk = h.lk)
theorem act_true (t : True' o s hon V D) {F : Place → PartySlot} {x : Bool} {n : Nat} (e : ∀ i, ActSame (D.partySlot i) (F i)) :
    True' o s hon V { D with partySlot := F, over := x, lates := n } := by
  have tm : ∀ i j u, term s { D with partySlot := F, over := x, lates := n } i j u = term s D i j u := fun i j u => by
    unfold term; rw [show (F u).ent = _ from (e u).2.2.2.1]
  have vt : ∀ u i, vtag s { D with partySlot := F, over := x, lates := n } u i = vtag s D u i := fun u i => by
    unfold vtag; rw [show (F u).m1 = _ from (e u).2.1]
  refine ⟨fun i a => ?_, fun i a b c => ?_, fun i => ?_, t.C, t.chalIx, t.sig⟩
  · obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12⟩ := e i
    have y := t.partySlot i a
    show PartySlotTrue s V _ i (F i)
    refine ⟨e1 ▸ y.named, e2 ▸ y.m1, e3 ▸ y.sum, fun k v c => ?_, e7 ▸ y.keys, e8 ▸ y.z, fun j u c => ?_, fun j u c => ?_, fun u c => ?_⟩
    · rw [e4] at c
      have z := y.ent k v c
      exact ⟨z.1, e5 ▸ z.2.1, fun q => by rw [e6, e12 (by rw [← q, c]; nofun)]; exact z.2.2 q⟩
    · rw [tm]; exact y.pass j u (e10 ▸ c)
    · rw [tm, e11]; exact y.tick j u (e9 ▸ c)
    · rw [vt]; exact y.deny u (e9 ▸ c)
  · show (F i).named = false ∧ (F i).m1 = none
    rw [(e i).1, (e i).2.1]; exact t.idle i a b c
  · show IsBytes ((F i).m1.getD []) ∧ ∀ k, IsBytes ((F i).tags k)
    rw [(e i).2.1, (e i).2.2.2.2.1]; exact t.bytes i
theorem act_grow (e : ActSame h h') (l : h.late = true → h'.late = true) (n : h.ended = true → h'.ended = true ∧ h'.sent = h.sent) :
    PartySlotGrow h h' := by
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12⟩ := e
  exact ⟨fun _ => e2, fun _ => e3, fun k _ => by rw [e4, e5]; exact ⟨rfl, rfl⟩, fun c => ⟨e6, e12 c⟩, e7 ▸ List.prefix_refl _, fun _ => e8,
    ⟨fun c => e1 ▸ c, l, n⟩, fun j u => by rw [e9, e10, e11]; exact ⟨id, id, fun c => ⟨c, rfl⟩⟩⟩
theorem act_wf (w : Wf o s D) {F : Place → PartySlot} {x : Bool} {n : Nat} (hx : D.over = true → x = true)
    (h1 : ∀ i ∈ s.S, PartySlotWf s { D with over := x } i (F i)) (h2 : ∀ i, PartySlotGrow (D.partySlot i) (F i)) :
    Wf o s { D with partySlot := F, over := x, lates := n } ∧ Grow D { D with partySlot := F, over := x, lates := n } :=
  have g : Grow { D with over := x } { D with partySlot := F, over := x, lates := n } :=
    ⟨h2, fun _ _ => rfl, ⟨fun _ => rfl, fun _ => ⟨rfl, id⟩⟩, fun c => ⟨c, rfl⟩, id, id⟩
  ⟨⟨fun i hi => (h1 i hi).mono g, w.len, w.up, w.chalIx, w.picks, w.sig⟩,
    h2, fun _ _ => rfl, ⟨fun _ => rfl, fun _ => ⟨rfl, id⟩⟩, fun c => ⟨c, rfl⟩, hx, id⟩
theorem mark_eq : (∃ F, mark s D late = { D with partySlot := F, lates := D.lates + if ¬ Stop s D ∧ late = true then 1 else 0 }) ∧ ∀ i, ∃ x : Bool,
    (mark s D late).partySlot i = { D.partySlot i with late := (D.partySlot i).late || x } ∧ (x = true → late = true ∧ waits D (D.partySlot i)) ∧
    (i ∈ s.S → ¬ Stop s D → late = true → waits D (D.partySlot i) → x = true) := by
  unfold mark
  by_cases c : ¬ Stop s D ∧ late = true
  · rw [if_pos c, if_pos c]
    refine ⟨⟨_, rfl⟩, fun i => ?_⟩
    by_cases m : i ∈ s.S
    · exact ⟨decide (waits D (D.partySlot i)), if_pos m, fun e => ⟨c.2, of_decide_eq_true e⟩, fun _ _ _ e => decide_eq_true e⟩
    · exact ⟨false, (if_neg m).trans (by rw [Bool.or_false]), nofun, fun e => absurd e m⟩
  · rw [if_neg c, if_neg c]
    exact ⟨⟨_, rfl⟩, fun i => ⟨false, by rw [Bool.or_false], nofun, fun _ a b => absurd ⟨a, b⟩ c⟩⟩
theorem act_late (w : PartySlotWf s D i h) (x : Bool) : PartySlotWf s D i { h with late := h.late || x } :=
  have l : h.late = true → (h.late || x) = true := fun c => by rw [c]; rfl
  ⟨w.chain, w.deep, w.keys, w.z, ⟨w.opn.1, w.opn.2.1, fun c => (w.opn.2.2.1 c).imp_right (.imp_right (.imp_left l)), w.opn.2.2.2⟩, w.last, w.gave,
    w.marks, w.said, fun a b => w.shut a (Bool.or_eq_false_iff.1 b).1, ⟨w.ended.1, fun c => (w.ended.2 c).imp_right (.imp_right
      (.imp (.imp_right l) (.imp_right (.imp_right (.imp_right (.imp_right (.imp_left l)))))))⟩, w.lk⟩
theorem act_mark : ∃ F n, mark s D late = { D with partySlot := F, over := D.over, lates := n } ∧
    ∀ i, ∃ x : Bool, F i = { D.partySlot i with late := (D.partySlot i).late || x } := by
  obtain ⟨⟨F, e⟩, k⟩ := mark_eq (s := s) (D := D) (late := late)
  refine ⟨F, _, e, fun i => ?_⟩
  obtain ⟨x, y, -⟩ := k i
  rw [e] at y
  exact ⟨x, y⟩
theorem mark_wf (w : Wf o s D) : Wf o s (mark s D late) ∧ Grow D (mark s D late) := by
  obtain ⟨F, n, e, k⟩ := act_mark (s := s) (D := D) (late := late)
  rw [e]
  refine act_wf w id (fun i hi => ?_) fun i => ?_ <;> obtain ⟨x, y⟩ := k i <;> rw [y]
  · exact act_late (w.partySlot i hi) x
  · exact act_grow ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩ (fun c => by show (_ || _) = true; rw [c]; rfl) fun c => ⟨c, rfl⟩
theorem mark_true (t : True' o s hon V D) : True' o s hon V (mark s D late) := by
  obtain ⟨F, n, e, k⟩ := act_mark (s := s) (D := D) (late := late)
  rw [e]
  refine act_true t fun i => ?_
  obtain ⟨x, y⟩ := k i
  rw [y]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩
theorem mark_closed (c : Closed D X) : Closed (mark s D late) X := by
  obtain ⟨F, n, e, k⟩ := act_mark (s := s) (D := D) (late := late)
  have q : ∀ i, (F i).ent = (D.partySlot i).ent ∧ (F i).pass = (D.partySlot i).pass ∧ (F i).keys = (D.partySlot i).keys ∧ (F i).z = (D.partySlot i).z ∧
      (F i).last = (D.partySlot i).last := fun i => by
    obtain ⟨x, y⟩ := k i
    rw [y]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  rw [e]
  exact ⟨fun a => c.zero fun i m => (q i).1 ▸ a i m, fun a => c.one fun i m => (q i).1 ▸ a i m, fun j a => c.bit j fun i m => (q i).1 ▸ a i m,
    fun j i m a b d => (c.row j i m a ((q i).1 ▸ b) ((q i).2.1 ▸ d)).imp_right fun z => (q i).2.2.1 ▸ z, fun a => c.z fun i m => (q i).2.2.2.1 ▸ a i m,
    fun i m a => c.pick i m ((q i).2.2.2.2 ▸ a)⟩
theorem act_stage (h : PartySlot) : stage h = 2 ∧ h.sum = none ∨ stage h = 3 ∧ h.sum ≠ none ∧ h.ent 1 = none ∨
    stage h = 4 ∧ h.ent 1 ≠ none ∧ h.ent 2 = none ∨ stage h = 5 ∧ h.ent 2 ≠ none := by
  unfold stage
  split
  · exact .inl ⟨rfl, ‹_›⟩
  split
  · exact .inr (.inl ⟨rfl, ‹_›, ‹_›⟩)
  split
  · exact .inr (.inr (.inl ⟨rfl, ‹_›, ‹_›⟩))
  · exact .inr (.inr (.inr ⟨rfl, ‹_›⟩))
theorem Turn.same {x : Bool} (t : Turn s D x i h h') : ActSame h h' ∧ h'.late = h.late ∧ (h.ended = true → h'.ended = true ∧ h'.sent = h.sent) := by
  cases t with
  | stay => exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩, rfl, fun c => ⟨c, rfl⟩⟩
  | ring _ d => exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩, rfl, fun c => ⟨c, rfl⟩⟩
  | ask _ _ _ _ e => exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩, rfl, fun c => by rw [e] at c; cases c⟩
  | give _ _ e => exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩, rfl, fun c => by rw [e] at c; cases c⟩
  | shut _ _ _ e => exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩, rfl, fun c => by rw [e] at c; cases c⟩
end Threshold.Moulin.Out
