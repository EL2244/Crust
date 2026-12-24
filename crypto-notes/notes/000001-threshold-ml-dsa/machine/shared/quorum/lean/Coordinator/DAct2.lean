import Coordinator.DAct1
/-! What act does to each party's slot. -/
namespace Threshold.Moulin.Out
open E2E hiding Head PartySlot
open MM hiding upd
open E2E.RO Fields Spec Classical
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable {o : Ops} {U : Setup} {s : Sheet} {hon : Place → Prop} {P : Place → Option SP} {V : Tru} {D D' D'' : PhaseCoord} {i u : Place}
  {h h' h'' : PartySlot} {j k : Nat} {a : Bytes} {late : Bool}

/-- A party's slot after ring and, if r, release. -/
def ActMid (s : Sheet) (D : PhaseCoord) (r : Prop) (i : Place) (h h' : PartySlot) : Prop :=
  let c := keyed D h ∧ h.named = false ∧ h.late = false ∧ h.ended = false ∧ h.opn = 0
  Due s D i ∧ h' = { h with opn := stage h, out := stage h, last := stage h, chk := h.keys.length, gave := offer s D i } ∨ ¬ Due s D i ∧
    (h' = h ∧ (r → c → D.done = false ∧ h.z ≠ none) ∨ c ∧ D.done = true ∧ h' = { h with out := 7, ended := true, sent := true } ∨
      c ∧ D.done = false ∧ h.z = none ∧ h' = { h with opn := 6, out := 6, ended := true, sent := true })
theorem act_two (h : PartySlot) : 2 ≤ stage h ∧ stage h ≤ 5 := by rcases act_stage h with e | e | e | e <;> omega
theorem act_mid (r : Prop) [Decidable r] : ∃ F, (if r then release s (ring s D) else ring s D) = { D with partySlot := F } ∧
    (∀ i, i ∉ s.S → F i = D.partySlot i) ∧ ∀ i ∈ s.S, ActMid s D r i (D.partySlot i) (F i) := by
  have a : ∀ i, ¬ Due s D i → (ring s D).partySlot i = D.partySlot i := fun i c => by
    show (if _ then (if _ then _ else _) else _) = _
    rw [if_neg c, ite_self]
  have b : ∀ i ∈ s.S, Due s D i → (ring s D).partySlot i = { D.partySlot i with
      opn := stage (D.partySlot i), out := stage (D.partySlot i), last := stage (D.partySlot i), chk := (D.partySlot i).keys.length, gave := offer s D i } :=
    fun i m c => (if_pos m).trans (if_pos c)
  by_cases y : r
  case neg =>
    rw [if_neg y]
    refine ⟨_, rfl, fun i m => if_neg m, fun i m => ?_⟩
    by_cases c : Due s D i
    · exact .inl ⟨c, b i m c⟩
    · exact .inr ⟨c, .inl ⟨a i c, fun z => absurd z y⟩⟩
  rw [if_pos y]
  refine ⟨_, rfl, fun i m => (if_neg m).trans (if_neg m), fun i m => ?_⟩
  show ActMid s D r i _ (if _ then _ else _)
  rw [if_pos m]
  by_cases c : Due s D i
  · rw [b i m c]
    exact .inl ⟨c, if_neg fun z => by have := z.2.2.2.2; have := act_two (D.partySlot i); dsimp only at *; omega⟩
  rw [a i c]
  refine .inr ⟨c, ?_⟩
  dsimp only
  split
  case isFalse z => exact .inl ⟨rfl, fun _ q => absurd ⟨q.1, by simp [q.2.1], by simp [q.2.2.1], by simp [q.2.2.2.1], q.2.2.2.2⟩ z⟩
  next z =>
  have q : keyed D (D.partySlot i) ∧ (D.partySlot i).named = false ∧ (D.partySlot i).late = false ∧ (D.partySlot i).ended = false ∧ (D.partySlot i).opn = 0 :=
    ⟨z.1, by simpa using z.2.1, by simpa using z.2.2.1, by simpa using z.2.2.2.1, z.2.2.2.2⟩
  split
  · next d => exact .inr (.inl ⟨q, d, rfl⟩)
  next d =>
  have d : D.done = false := Bool.eq_false_iff.2 d
  split
  · next v => exact .inr (.inr ⟨q, d, v, rfl⟩)
  · next v => exact .inl ⟨rfl, fun _ _ => ⟨d, v⟩⟩
theorem act_close {F : Place → PartySlot} (m : i ∈ s.S) : ((F i).ended = true → (close s { D with partySlot := F }).partySlot i = F i) ∧
    Turn s D true i (F i) ((close s { D with partySlot := F }).partySlot i) ∧ ((F i).named = false → ((close s { D with partySlot := F }).partySlot i).ended = true) := by
  have e : (close s { D with partySlot := F }).partySlot i = if (F i).ended ∨ (F i).named then F i else
      { F i with out := if keyed D (F i) then 7 else 8, ended := true, sent := decide (keyed D (F i)) } := if_pos m
  rw [e]
  by_cases c : (F i).ended = true ∨ (F i).named = true
  · rw [if_pos c]; exact ⟨fun _ => rfl, .stay (fun _ => c) nofun, fun n => c.resolve_right (by simp [n])⟩
  rw [if_neg c]
  have a : (F i).ended = false := Bool.eq_false_iff.2 fun z => c (.inl z)
  have b : (F i).named = false := Bool.eq_false_iff.2 fun z => c (.inr z)
  refine ⟨fun z => absurd (.inl z) c, ?_, fun _ => rfl⟩
  by_cases y : keyed D (F i)
  · rw [if_pos y, decide_eq_true y]; exact .give y b a (.inl rfl)
  · rw [if_neg y, decide_eq_false y]; exact .shut rfl y b a
theorem act_keys {r : Prop} (e : ActMid s D r i h h') : h'.keys = h.keys ∧ h'.named = h.named := by
  rcases e with ⟨-, rfl⟩ | ⟨-, ⟨rfl, -⟩ | ⟨-, -, rfl⟩ | ⟨-, -, -, rfl⟩⟩ <;> exact ⟨rfl, rfl⟩
theorem acted (ov : D.over = false) : Acted s D (act s D late) late := by
  unfold act
  by_cases c : Stop s D ∨ 9 ≤ D.lates
  · rw [if_pos c]
    exact ⟨⟨rfl, fun i m => if_neg m⟩, fun i m => (act_close (F := D.partySlot) m).2.1, fun _ => rfl, fun _ => c.imp_right .inl, nofun,
      fun _ i m _ n _ _ _ => (act_close (F := D.partySlot) m).2.2 n⟩
  rw [if_neg c]
  dsimp only
  have r1 : (s.S.filter fun i => keyed (ring s D) ((ring s D).partySlot i) ∧ ¬ ((ring s D).partySlot i).named) =
      s.S.filter fun i => keyed D (D.partySlot i) ∧ ¬ (D.partySlot i).named := List.filter_congr fun i m => by
    obtain ⟨F, e, -, k⟩ := act_mid (s := s) (D := D) False
    rw [if_neg id] at e
    have z := act_keys (k i m)
    rw [e]
    exact decide_eq_decide.2 (by unfold keyed; dsimp only; rw [z.1, z.2])
  rw [r1]
  obtain ⟨F, e, k0, k⟩ := act_mid (s := s) (D := D) ((ring s D).done = true ∨ (ring s D).refused = true ∨
    2 * s.f < (s.S.filter fun i => keyed D (D.partySlot i) ∧ ¬ (D.partySlot i).named).length ∨ ¬ Busy s (ring s D))
  have r2 : ¬ Busy s { D with partySlot := F } → (ring s D).done = true ∨ (ring s D).refused = true ∨
      2 * s.f < (s.S.filter fun i => keyed D (D.partySlot i) ∧ ¬ (D.partySlot i).named).length ∨ ¬ Busy s (ring s D) := fun z =>
    Classical.byContradiction fun y => y (.inr (.inr (.inr (by rw [if_neg y] at e; rw [e]; exact z))))
  rw [e]
  clear e
  split
  · next y =>
    refine ⟨⟨rfl, k0⟩, fun i m => ?_, fun z => absurd z c, fun z => absurd (ov.symm.trans z) nofun, fun _ => y.imp_right (·.2),
      fun z i m a b d q v => ?_⟩
    · show Turn s D D.over i _ (F i)
      rcases k i m with ⟨a, e⟩ | ⟨a, ⟨e, -⟩ | ⟨q, d, e⟩ | ⟨q, d, v, e⟩⟩ <;> rw [e]
      · exact .ring ov a
      · exact .stay (fun z => by rw [ov] at z; cases z) fun _ => a
      · exact .give q.1 q.2.1 q.2.2.2.1 (.inr ⟨q.2.2.2.2, d⟩)
      · exact .ask ov q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 d v
    · show (F i).ended = true
      rcases k i m with ⟨x, -⟩ | ⟨-, ⟨e, x⟩ | ⟨-, -, e⟩ | ⟨-, -, -, e⟩⟩
      · exact absurd a x.2.2.2.2.1
      · rw [e]
        refine Classical.byContradiction fun n => ?_
        have := x (z.imp_right fun z => .inr (.inl z)) ⟨a, b, d, Bool.eq_false_iff.2 n, q⟩
        rcases v with v | v
        · rw [this.1] at v; cases v
        · exact this.2 v
      · rw [e]
      · rw [e]
  next y =>
  have nb : ¬ Busy s { D with partySlot := F } := fun z => y (.inl z)
  have k' : ∀ i ∈ s.S, ¬ Due s D i ∧ (F i = D.partySlot i ∧ (keyed D (D.partySlot i) ∧ (D.partySlot i).named = false ∧ (D.partySlot i).late = false ∧
      (D.partySlot i).ended = false ∧ (D.partySlot i).opn = 0 → (D.partySlot i).z ≠ none) ∨ (keyed D (D.partySlot i) ∧ (D.partySlot i).named = false ∧ (D.partySlot i).late = false ∧
      (D.partySlot i).ended = false ∧ (D.partySlot i).opn = 0) ∧ D.done = true ∧ F i = { D.partySlot i with out := 7, ended := true, sent := true }) := fun i m => by
    rcases k i m with ⟨-, e⟩ | ⟨a, ⟨e, x⟩ | x | ⟨-, -, -, e⟩⟩
    · refine absurd ⟨i, m, ?_⟩ nb
      show 2 ≤ (F i).out ∧ (F i).out ≤ 6
      rw [e]; have := act_two (D.partySlot i); dsimp only; omega
    · exact ⟨a, .inl ⟨e, fun q => (x (r2 nb) q).2⟩⟩
    · exact ⟨a, .inr x⟩
    · refine absurd ⟨i, m, ?_⟩ nb
      show 2 ≤ (F i).out ∧ (F i).out ≤ 6
      rw [e]; dsimp only; omega
  refine ⟨⟨rfl, fun i m => (if_neg m).trans (k0 i m)⟩, fun i m => ?_, fun _ => rfl, fun _ => .inr (.inr ⟨?_, fun i m => ⟨(k' i m).1, fun a b d q v => ?_⟩⟩),
    nofun, fun _ i m _ n _ _ _ => (act_close m).2.2 ((act_keys (k i m)).2.trans n)⟩
  · show Turn s D true i _ _
    rcases (k' i m).2 with ⟨e, -⟩ | ⟨q, d, e⟩
    · rw [← e]; exact (act_close m).2.1
    · rw [(act_close m).1 (by rw [e]), e]; exact .give q.1 q.2.1 q.2.2.2.1 (.inl rfl)
  · cases late
    · refine .inr fun i m z => ?_
      rcases (k' i m).2 with ⟨e, -⟩ | ⟨q, -⟩
      · exact y (.inr ⟨nofun, i, m, by rw [← e] at z; exact z⟩)
      · exact z.1 q.2.2.2.2
    · exact .inl rfl
  · exact (k' i m).2.elim (fun z => .inr (z.2 ⟨a, b, d, q, v⟩)) fun z => .inl z.2.1
theorem Acted.partySlot (e : Acted s D D' late) (i : Place) : ActSame (D.partySlot i) (D'.partySlot i) ∧ (D'.partySlot i).late = (D.partySlot i).late ∧
    ((D.partySlot i).ended = true → (D'.partySlot i).ended = true ∧ (D'.partySlot i).sent = (D.partySlot i).sent) := by
  by_cases m : i ∈ s.S
  · exact (e.turn i m).same
  · rw [e.same.2 i m]; exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩, rfl, fun c => ⟨c, rfl⟩⟩
theorem act_ring (w : PartySlotWf s D i (D.partySlot i)) (g7 : D.chalIx ≠ 7) (d : Due s D i) : PartySlotWf s D i { D.partySlot i with
    opn := stage (D.partySlot i), out := stage (D.partySlot i), last := stage (D.partySlot i), chk := (D.partySlot i).keys.length, gave := offer s D i } := by
  have t := act_two (D.partySlot i)
  have st := act_stage (D.partySlot i)
  obtain ⟨d1, d2, d3, d4, d5, d6⟩ := d
  have m1 : (D.partySlot i).m1 ≠ none := ((w.opn.2.2.1 (by omega)).resolve_right fun z => z.elim d2 fun z => d3 z.1)
  have sm : ∀ {α : Type} {x : Option α}, x.isSome = true → x ≠ none := fun c z => by rw [z] at c; cases c
  have e1 : stage (D.partySlot i) = 2 ∨ stage (D.partySlot i) = 3 → (D.partySlot i).ent 1 = none := fun z => by
    rcases st with a | a | a | a
    · exact Classical.byContradiction fun n => (w.chain.2.2.2.1 n).1 a.2
    · exact a.2.2
    all_goals omega
  have e2 : stage (D.partySlot i) = 4 → (D.partySlot i).ent 2 = none := fun z => by
    rcases st with a | a | a | a
    case inr.inr.inl => exact a.2.2
    all_goals omega
  have e5 : stage (D.partySlot i) = 5 → (D.partySlot i).ent (2 + (D.partySlot i).keys.length) ≠ none := fun z => by
    cases e : (D.partySlot i).keys.length with
    | zero =>
      rcases st with a | a | a | a
      case inr.inr.inr => exact a.2
      all_goals omega
    | succ n =>
      obtain ⟨-, ⟨-, a | a⟩, b⟩ := w.keys n (by omega)
      · rw [show 2 + (n + 1) = 3 + n by omega]; exact (b a.1).resolve_right d2
      · exact absurd ⟨a.2.1, by omega⟩ d5
  refine ⟨w.chain, w.deep, w.keys, w.z, ⟨by dsimp only; omega, fun z => by dsimp only at z; omega, fun _ => .inl m1, fun _ _ => rfl, e1, e2,
    fun z => by dsimp only at z; omega⟩, ⟨.inr t.1, Nat.le_refl _, fun _ => m1, fun z => ?_, fun z => ?_, fun z => ?_⟩, fun u c => ?_,
    fun j u c => ?_, w.said, fun _ _ => ⟨fun a b => absurd a b, fun a b => absurd a b, fun _ _ a b => absurd a b⟩,
    ⟨w.ended.1, fun z => absurd z d4⟩, w.lk⟩
  · dsimp only at z; rw [z] at d6; exact sm d6.2.1
  · dsimp only at z; rw [z] at d6; exact ⟨sm d6.2.1, g7⟩
  · dsimp only at z; rw [z] at d6; exact ⟨e5 z, sm d6.1⟩
  · have c := of_decide_eq_true c
    refine ⟨c.1, by dsimp only; omega, fun z => ?_, fun z => ?_, fun z => ?_, fun z => ?_⟩ <;> dsimp only at z <;> rw [z] at c
    · exact sm c.2
    · exact sm (of_decide_eq_true (p := has D 0 u) c.2).2
    · exact sm (of_decide_eq_true (p := has D 1 u) c.2).2
    · have c := (of_decide_eq_true (p := gives D i (D.partySlot i).keys.length u ∧ ¬ (D.partySlot i).pass (D.partySlot i).keys.length u = true) c.2).1
      exact ⟨sm c.2.1.2, fun _ => Bool.eq_false_iff.2 c.2.2⟩
  · have z := w.marks j u c
    have := w.last.2.1
    exact ⟨z.1, by have := z.2.1; dsimp only; omega, z.2.2⟩
theorem Acted.wf (hs : SOk s) (w : Wf o s D) (ov : D.over = false) (e : Acted s D D' late) : Wf o s D' ∧ Grow D D' := by
  rw [e.same.1]
  refine act_wf (n := D.lates) w (fun z => by rw [ov] at z; cases z) (fun i m => ?_) fun i =>
    act_grow (e.partySlot i).1 (fun z => (e.partySlot i).2.1.trans z) (e.partySlot i).2.2
  have g : Grow D { D with over := D'.over } := (act_wf (F := D.partySlot) (n := D.lates) (s := { s with S := [] }) (o := o)
    ⟨nofun, w.len, w.up, w.chalIx, w.picks, w.sig⟩ (fun z => by rw [ov] at z; cases z) nofun fun _ => .refl _).2
  have t := e.turn i m
  have n := e.ends
  have y := (w.partySlot i m).mono g
  generalize D'.partySlot i = h' at t
  cases t with
  | stay => exact y
  | ring a d =>
    refine (act_ring (w.partySlot i m) (fun z => ?_) d).mono g
    have dn : D.done = true := by rcases w.chalIx with b | b | b | b <;> first | exact b.2.1 | omega
    rw [n (.inl (.inr ⟨dn, hs.n.2.2 _ (by omega)⟩))] at a; cases a
  | ask _ k a b c d _ z =>
    have q := y.shut a b
    refine ⟨y.chain, y.deep, y.keys, y.z, ⟨Nat.le_refl _, nofun, fun _ => .inl ?_, fun _ z => by dsimp only at z; omega, fun z => by dsimp only at z; omega,
      nofun, fun _ => ⟨k, rfl, z⟩⟩, y.last, fun u v => ?_, y.marks, y.said, fun _ _ => ⟨fun v _ => q.1 v (by omega), fun v _ => q.2.1 v (by omega),
      fun j l v _ => q.2.2 j l v (by omega)⟩, ⟨fun _ => ⟨k, rfl⟩, fun _ => .inr ⟨.inr rfl, .inr ⟨rfl, .inr (.inr (.inl rfl))⟩⟩⟩, y.lk⟩
    · exact (y.opn.2.2.1 (by omega)).resolve_right fun v => by simp [a, b] at v
    · have x := y.gave u v
      exact ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, fun l => ⟨(x.2.2.2.2.2 l).1, nofun⟩⟩
  | give k a b c =>
    exact ⟨y.chain, y.deep, y.keys, y.z, ⟨y.opn.1, y.opn.2.1, fun z => (y.opn.2.2.1 z).imp_right (.imp_right (.imp_right fun _ => rfl)), y.opn.2.2.2.1,
      y.opn.2.2.2.2.1, y.opn.2.2.2.2.2.1, fun z => ⟨k, rfl, (y.opn.2.2.2.2.2.2 z).2.2⟩⟩, y.last, y.gave, y.marks, y.said, y.shut,
      ⟨fun _ => ⟨k, rfl⟩, fun _ => c.imp_right fun c => ⟨.inl c.1, .inr ⟨rfl, .inl c.2⟩⟩⟩, y.lk⟩
  | shut c k a b =>
    exact ⟨y.chain, y.deep, y.keys, y.z, ⟨y.opn.1, y.opn.2.1, fun z => (y.opn.2.2.1 z).imp_right (.imp_right (.imp_right fun _ => rfl)), y.opn.2.2.2.1,
      y.opn.2.2.2.2.1, y.opn.2.2.2.2.2.1, fun z => absurd (y.opn.2.2.2.2.2.2 z).1 k⟩, y.last, y.gave, y.marks, y.said, y.shut,
      ⟨nofun, fun _ => .inl c⟩, y.lk⟩
theorem Acted.true (t : True' o s hon V D) (_F : Face o U s hon P V) (e : Acted s D D' late) : True' o s hon V D' := by
  rw [e.same.1]
  exact act_true (n := D.lates) t fun i => (e.partySlot i).1
end Threshold.Moulin.Out
