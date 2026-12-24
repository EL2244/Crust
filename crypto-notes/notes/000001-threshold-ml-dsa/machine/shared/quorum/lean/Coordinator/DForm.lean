import Coordinator.DGoal
import Coordinator.DClosed
/-! The moves of the stage, and what holds after them in any case. -/
namespace Threshold.Moulin.Out
open E2E hiding Head PartySlot
open MM hiding upd
open E2E.RO Fields Spec Classical
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable {o : Ops} {U : Setup} {s : Sheet} {hon : Place → Prop} {P : Place → Option SP} {D D' D'' : PhaseCoord} {i u : Place}
  {h h' h'' : PartySlot} {X : List Place} {j k : Nat} {a : Bytes} {late : Bool}
variable {t t' : Pit} {m : Move} {c : Bytes}

structure Form (o : Ops) (s : Sheet) (t : Pit) : Prop where
  wf : Wf o s t.D
  quiet : Quiet t.D
  off : ∀ i, i ∉ s.S → t.queue i = []
  told : t.told = [] ∧ t.full = 0 ∧ t.lates = 0 ∨ ∃ N, t.told = report s N ∧ Wf o s N ∧ Grow N t.D ∧
    (N.chalIx = t.D.chalIx ∧ N.done = t.D.done ∧ N.over = t.D.over) ∧ ∀ i, (N.partySlot i).sent = (t.D.partySlot i).sent ∧
      (t.D.over = true → (N.partySlot i).named = (t.D.partySlot i).named ∧ (N.partySlot i).late = (t.D.partySlot i).late)
  lates : (t.D.over = false → t.D.lates = t.lates ∧ t.lates ≤ 8) ∧ (t.kept = true → t.lates ≤ t.full)
/-- An answer a from i comes. -/
structure Took (o : Ops) (s : Sheet) (t t' : Pit) (i : Place) (a : Bytes) : Prop where
  D : t'.D = take o s t.D i a
  rest : t'.told = t.told ∧ t'.full = t.full ∧ t'.lates = t.lates ∧ (t'.kept = true → t.kept = true)
  other : ∀ u, u ≠ i → t'.P u = t.P u ∧ t'.queue u = t.queue u
/-- From a corrupt holder, from the process, or in its place. -/
def How (o : Ops) (U : Setup) (s : Sheet) (hon : Place → Prop) (X : List Place) (t t' : Pit) (i : Place) (a : Bytes) : Prop :=
  ¬ hon i ∧ IsBytes a ∧ t'.queue i = t.queue i ∨ ∃ c, t.queue i = c :: t'.queue i ∧ (a = [] ∧ i ∉ X ∧ t'.P i = t.P i ∨
    hon i ∧ serveS o U s (t.P i) i c = (a, t'.P i) ∧ (t'.kept = true → ¬ (i ∈ X ∧ c.head? = some 7 ∧ a = [])))
/-- A wave that leaves the state N of the coordinator before the calls go out. -/
structure Waved (o : Ops) (s : Sheet) (X : List Place) (t t' : Pit) (late : Bool) (N : PhaseCoord) (lk : Place → Nat) : Prop where
  D : t'.D = dialed s N lk ∧ t'.P = t.P ∧ t'.told = report s N
  queue : ∀ i, t'.queue i = if i ∈ s.S then t.queue i ++ [callOf s t'.D i (N.partySlot i).out].filter (· ≠ []) else t.queue i
  count : (t'.full = t.full + if ∀ i ∈ X, t.queue i = [] then 1 else 0) ∧ t'.lates = t.lates + late.toNat ∧
    (t'.kept = true → t.kept = true ∧ (late = true → ∀ i ∈ X, t.queue i = []))
  how : t.D.over = true ∧ N = t.D ∨ t.D.over = false ∧ Acted s (mark s (think o s t.D) late) N late
  out : ∀ i, ((N.partySlot i).out = 4 → (N.partySlot i).ent 2 = none) ∧ (i ∉ s.S → (N.partySlot i).out = 0)
def Moved (o : Ops) (U : Setup) (s : Sheet) (hon : Place → Prop) (X : List Place) (t t' : Pit) : Prop :=
  t' = t ∨ (∃ i a, Took o s t t' i a ∧ How o U s hon X t t' i a) ∨ ∃ late N lk, Waved o s X t t' late N lk
/-- The state of the coordinator before act. -/
theorem mid_facts (w : Wf o s D) (qu : Quiet D) : let E := mark s (think o s D) late
    Wf o s E ∧ Grow (think o s D) E ∧ Grow D E ∧ Quiet E ∧ E.over = D.over ∧ (Stop s E ↔ Stop s (think o s D)) ∧
    (E.lates = D.lates + if ¬ Stop s E ∧ late = true then 1 else 0) ∧ ∀ i, let h := D.partySlot i; let h' := E.partySlot i
      (h'.opn = h.opn ∧ h'.ended = h.ended ∧ h'.sent = h.sent ∧ h'.gave = h.gave ∧ h'.lk = h.lk ∧ h'.chk = h.chk ∧ h'.said = h.said ∧
        rank h' = rank h) ∧ h'.last = h.last ∧ (late = false ∨ h.opn = 0 → h'.late = h.late) ∧
      (i ∈ s.S → ¬ Stop s E → late = true → h'.late = false → ¬ waits E h') := by
  intro E
  have k := think_thinks w
  obtain ⟨w1, g1⟩ := mark_wf (late := late) k.wf
  obtain ⟨⟨G, e⟩, z⟩ := mark_eq (s := s) (D := think o s D) (late := late)
  have st : Stop s E ↔ Stop s (think o s D) := by unfold E; rw [e]; rfl
  have dn : E.done = (think o s D).done := by unfold E; rw [e]
  have at' : ∀ i, let h := D.partySlot i; let y := (think o s D).partySlot i; y.opn = h.opn ∧ y.out = h.out ∧ y.last = h.last ∧ y.lk = h.lk ∧ y.chk = h.chk ∧
      y.late = h.late ∧ y.ended = h.ended ∧ y.sent = h.sent ∧ y.m1 = h.m1 ∧ y.m3 = h.m3 ∧ y.gave = h.gave ∧ y.said = h.said ∧ y.pass = h.pass ∧
      y.tick = h.tick := fun i => by simpa only [PartySlot.ctl, Prod.mk.injEq] using k.ctl.2 i
  refine ⟨w1, g1, k.grow.trans g1, fun i => ?_, ?_, st, ?_, fun i => ?_⟩
  · obtain ⟨y, a, -⟩ := z i
    rw [a]; exact (at' i).2.1.trans (qu i)
  · unfold E; rw [e]; exact k.ctl.1.1
  · rw [st, ← k.ctl.1.2]; unfold E; rw [e]
  · obtain ⟨y, a, b, d⟩ := z i
    obtain ⟨a1, -, a3, a4, a5, a6, a7, a8, a9, -, a11, a12, -⟩ := at' i
    have a : E.partySlot i = _ := a
    rw [a]
    refine ⟨⟨a1, a7, a8, a11, a4, a5, a12, ?_⟩, a3, fun v => ?_, fun v1 v2 v3 v4 v5 => ?_⟩
    · unfold rank; dsimp only; rw [a9, k.ent i 1 (by omega), k.ent i 2 (by omega)]
    · have : y = false := Bool.eq_false_iff.2 fun e => v.elim (fun v => by rw [(b e).1] at v; cases v) fun v => (b e).2.1 (a1.trans v)
      rw [this, ← a6]; exact Bool.or_false _
    · rw [d v1 ((not_congr st).1 v2) v3 (by unfold waits at v5 ⊢; rw [dn] at v5; exact v5)] at v4
      simp at v4
theorem move_cases (hs : SOk s) (f : Form o s t) (m : Move) : Moved o U s hon X t (t.move o U s hon X m) := by
  have un : ∀ {α : Type} {g : Place → α} {i u : Place} {y : α}, u ≠ i → upd g i y u = g u := fun ne => if_neg ne
  have us : ∀ {α : Type} {g : Place → α} {i : Place} {y : α}, upd g i y i = y := if_pos rfl
  cases m with
  | xof | drop => exact .inl rfl
  | hand k a =>
    unfold Pit.move; dsimp only; split
    · next y => exact .inr (.inl ⟨_, _, ⟨rfl, ⟨rfl, rfl, rfl, id⟩, fun _ _ => ⟨rfl, rfl⟩⟩, .inl ⟨y.2, fun v hv => by
        obtain ⟨z, -, rfl⟩ := List.mem_map.1 hv; exact z.isLt, rfl⟩⟩)
    · exact .inl rfl
  | take k =>
    unfold Pit.move; dsimp only; split
    · next c e =>
      split
      · next y =>
        refine .inr (.inl ⟨_, _, ⟨rfl, ⟨rfl, rfl, rfl, fun z => (Bool.and_eq_true_iff.1 z).1⟩, fun _ ne => ⟨un ne, un ne⟩⟩, .inr ⟨c, ?_, .inr ⟨y, ?_,
          fun z => of_decide_eq_true (Bool.and_eq_true_iff.1 z).2⟩⟩⟩)
        · dsimp only; rw [us]; obtain ⟨l, v⟩ := List.head?_eq_some_iff.1 e; rw [v]; rfl
        · dsimp only; rw [us]
      · exact .inl rfl
    · exact .inl rfl
  | skip k =>
    unfold Pit.move; dsimp only; split
    · next y =>
      obtain ⟨c, l, e⟩ := List.exists_cons_of_ne_nil y.1
      exact .inr (.inl ⟨_, _, ⟨rfl, ⟨rfl, rfl, rfl, id⟩, fun _ ne => ⟨rfl, un ne⟩⟩, .inr ⟨c, by dsimp only; rw [us, e]; rfl, .inl ⟨rfl, y.2, rfl⟩⟩⟩)
    · exact .inl rfl
  | next y =>
    generalize hl : decide (y.nat.headD 0 = 1) = late
    have how : t.D.over = true ∧ next o s t.D late = t.D ∨ t.D.over = false ∧ Acted s (mark s (think o s t.D) late) (next o s t.D late) late := by
      rw [next_eq]; split
      · next v => exact .inl ⟨v, rfl⟩
      · next v => exact .inr ⟨Bool.eq_false_iff.2 v, acted ((mid_facts f.wf f.quiet).2.2.2.2.1.trans (Bool.eq_false_iff.2 v))⟩
    have out : ∀ i, ((next o s t.D late).partySlot i).out ≠ 1 ∧ (((next o s t.D late).partySlot i).out = 4 → ((next o s t.D late).partySlot i).ent 2 = none) ∧
        (i ∉ s.S → ((next o s t.D late).partySlot i).out = 0) := fun i => how.elim (fun v => by rw [v.2, f.quiet i]; exact ⟨nofun, nofun, fun _ => rfl⟩)
      fun v => v.2.out (mid_facts f.wf f.quiet).2.2.2.1 i
    obtain ⟨lk, e⟩ := move_next (o := o) (U := U) (hon := hon) (X := X) hs t y (by rw [hl]; exact fun i => (out i).1)
    rw [hl] at e
    refine .inr (.inr ⟨late, next o s t.D late, lk, ?_⟩)
    rw [e]
    exact ⟨⟨rfl, rfl, rfl⟩, fun _ => rfl, ⟨rfl, rfl, fun z => ⟨(Bool.and_eq_true_iff.1 z).1, fun v =>
      (of_decide_eq_true (Bool.and_eq_true_iff.1 z).2).resolve_right (by rw [v]; nofun)⟩⟩, how, fun i => (out i).2⟩
theorem Waved.mid (hs : SOk s) (f : Form o s t) {N lk} (e : Waved o s X t t' late N lk) :
    Wf o s N ∧ Grow t.D N ∧ Wf o s t'.D ∧ Grow N t'.D ∧ Quiet t'.D := by
  have a : Wf o s N ∧ Grow t.D N := e.how.elim (fun v => by rw [v.2]; exact ⟨f.wf, .refl _⟩) fun v =>
    let z := mid_facts (late := late) f.wf f.quiet; let y := v.2.wf hs z.1 (z.2.2.2.2.1.trans v.1); ⟨y.1, z.2.2.1.trans y.2⟩
  rw [e.D.1]
  exact ⟨a.1, a.2, dialed_wf a.1 e.out lk⟩
theorem form_move (hs : SOk s) (f : Form o s t) {r : Pit} (mv : Moved o U s hon X t r) :
    Form o s r ∧ Grow t.D r.D ∧ (r.kept = true → t.kept = true) := by
  rcases mv with rfl | ⟨i, a, e, hw⟩ | ⟨late, N, lk, e⟩
  · exact ⟨f, .refl _, id⟩
  · obtain ⟨w, g⟩ := take_wf (i := i) (a := a) f.wf
    obtain ⟨h', y, z, -⟩ := take_eq (o := o) (s := s) (D := t.D) (i := i) (a := a)
    simp only [Prod.mk.injEq] at z
    have at' : ∀ u, (r.D.partySlot u).out = (t.D.partySlot u).out ∧ (r.D.partySlot u).sent = (t.D.partySlot u).sent := fun u => by
      rw [e.D, y]
      by_cases c : u = i
      · rw [c, put_self]; exact ⟨z.1, z.2.2.2.2.1⟩
      · rw [put_ne c]; exact ⟨rfl, rfl⟩
    have gl : r.D.chalIx = t.D.chalIx ∧ r.D.done = t.D.done ∧ r.D.over = t.D.over ∧ r.D.lates = t.D.lates := by rw [e.D, y]; exact ⟨rfl, rfl, rfl, rfl⟩
    rw [← e.D] at w g
    refine ⟨⟨w, fun u => (at' u).1.trans (f.quiet u), fun u hu => ?_, ?_, ?_⟩, g, e.rest.2.2.2⟩
    · by_cases c : u = i
      · have v := f.off u hu
        rw [c] at v ⊢
        rcases hw with hw | ⟨_, hw, -⟩
        · exact hw.2.2.trans v
        · rw [v] at hw; cases hw
      · exact (e.other u c).2.trans (f.off u hu)
    · show r.told = [] ∧ r.full = 0 ∧ r.lates = 0 ∨ ∃ N, r.told = _ ∧ _ ∧ _ ∧ (_ = r.D.chalIx ∧ _ = r.D.done ∧ _ = r.D.over) ∧ _
      rw [e.rest.1, e.rest.2.1, e.rest.2.2.1, gl.1, gl.2.1, gl.2.2.1]
      refine f.told.imp_right fun ⟨N, a1, a2, a3, a4, a5⟩ => ⟨N, a1, a2, a3.trans g, a4, fun u => ⟨(a5 u).1.trans (at' u).2.symm, fun v => ?_⟩⟩
      have v : t.D.over = true := gl.2.2.1 ▸ v
      show _ = (r.D.partySlot u).named ∧ _ = (r.D.partySlot u).late
      rw [e.D, take_off (.inl v)]
      exact (a5 u).2 v
    · show (r.D.over = false → r.D.lates = r.lates ∧ r.lates ≤ 8) ∧ (r.kept = true → r.lates ≤ r.full)
      rw [e.rest.2.1, e.rest.2.2.1, gl.2.2.1, gl.2.2.2]
      exact ⟨f.lates.1, fun v => f.lates.2 (e.rest.2.2.2 v)⟩
  · obtain ⟨w, g, w', g', qu⟩ := e.mid hs f
    have gl : N.chalIx = r.D.chalIx ∧ N.done = r.D.done ∧ N.over = r.D.over ∧ N.lates = r.D.lates := by rw [e.D.1]; exact ⟨rfl, rfl, rfl, rfl⟩
    refine ⟨⟨w', qu, fun u hu => (e.queue u).trans ((if_neg hu).trans (f.off u hu)), .inr ⟨N, e.D.2.2, w, g', ⟨gl.1, gl.2.1, gl.2.2.1⟩, fun u => ?_⟩,
      fun v => ?_, fun v => ?_⟩, g.trans g', fun v => (e.count.2.2 v).1⟩
    · obtain ⟨_, _, y, -⟩ := act_dialed (s := s) (D := N) lk u
      show _ = (r.D.partySlot u).sent ∧ (_ → _ = (r.D.partySlot u).named ∧ _ = (r.D.partySlot u).late)
      rw [e.D.1, y]; exact ⟨rfl, fun _ => ⟨rfl, rfl⟩⟩
    · have v : N.over = false := gl.2.2.1.trans v
      obtain ⟨y, z⟩ := e.how.resolve_left fun y => by rw [y.2, y.1] at v; cases v
      have b := (mid_facts (late := late) f.wf f.quiet).2.2.2.2.2.2.1
      have ns := fun k => Bool.eq_false_iff.1 v (z.ends k)
      have := f.lates.1 y
      have := z.done.2.2
      have := e.count.2.1
      have := gl.2.2.2
      have : ¬ 9 ≤ (mark s (think o s t.D) late).lates := fun k => ns (.inr k)
      show r.D.lates = r.lates ∧ r.lates ≤ 8
      cases late
      · rw [if_neg (by simp)] at b; simp only [Bool.toNat_false] at *; omega
      · rw [if_pos ⟨fun k => ns (.inl k), rfl⟩] at b; simp only [Bool.toNat_true] at *; omega
    · have := f.lates.2 (e.count.2.2 v).1
      have a := e.count.1
      have := e.count.2.1
      show r.lates ≤ r.full
      cases late
      · simp only [Bool.toNat_false] at *; omega
      · rw [if_pos ((e.count.2.2 v).2 rfl)] at a; simp only [Bool.toNat_true] at *; omega
theorem form_start : Form o s (.start s P) :=
  ⟨wf_init, fun _ => rfl, fun _ hi => if_neg hi, .inl ⟨rfl, rfl, rfl⟩, fun _ => ⟨rfl, Nat.zero_le _⟩, fun _ => Nat.le_refl _⟩
theorem form_run (hs : SOk s) : ∀ (l : List Move) {t : Pit}, Form o s t → let t' := l.foldl (Pit.move o U s hon X) t
    Form o s t' ∧ Grow t.D t'.D ∧ (t'.kept = true → t.kept = true)
  | [], _, f => ⟨f, .refl _, id⟩
  | m :: l, _, f => let a := form_move hs f (move_cases hs f m); let b := form_run hs l a.1; ⟨b.1, a.2.1.trans b.2.1, fun v => a.2.2 (b.2.2 v)⟩
end Threshold.Moulin.Out
