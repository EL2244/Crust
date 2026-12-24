import Coordinator.DInv
import Honest.FChalIx
/-! What is kept stays, and the invariants move with it. -/
namespace Threshold.Moulin.Out
open E2E hiding Head PartySlot
open MM hiding upd
open E2E.RO Fields Spec Classical
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable {o : Ops} {s : Sheet} {D D' D'' : PhaseCoord} {i u : Place} {h h' h'' : PartySlot} {j k : Nat} {a : Bytes}

theorem PartySlotGrow.refl (h : PartySlot) : PartySlotGrow h h :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ _ => ⟨rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩, List.prefix_refl _, fun _ => rfl, ⟨id, id, fun c => ⟨c, rfl⟩⟩,
    fun _ _ => ⟨id, id, fun c => ⟨c, rfl⟩⟩⟩
theorem db_ne {α : Type} {x y : Option α} (e : x ≠ none → y = x) (c : x ≠ none) : y ≠ none := by rw [e c]; exact c
theorem PartySlotGrow.ent_ne (a : PartySlotGrow h h') (c : h.ent k ≠ none) : h'.ent k ≠ none := db_ne (fun c => (a.ent k c).1) c
theorem PartySlotGrow.trans (a : PartySlotGrow h h') (b : PartySlotGrow h' h'') : PartySlotGrow h h'' where
  m1 c := (b.m1 (db_ne a.m1 c)).trans (a.m1 c)
  sum c := (b.sum (db_ne a.sum c)).trans (a.sum c)
  ent k c := ⟨(b.ent k (a.ent_ne c)).1.trans (a.ent k c).1, (b.ent k (a.ent_ne c)).2.trans (a.ent k c).2⟩
  m3 c := ⟨(b.m3 (a.ent_ne c)).1.trans (a.m3 c).1, (b.m3 (a.ent_ne c)).2.trans (a.m3 c).2⟩
  keys := a.keys.trans b.keys
  z c := (b.z (db_ne a.z c)).trans (a.z c)
  flags := ⟨fun c => b.flags.1 (a.flags.1 c), fun c => b.flags.2.1 (a.flags.2.1 c), fun c =>
    ⟨(b.flags.2.2 (a.flags.2.2 c).1).1, (b.flags.2.2 (a.flags.2.2 c).1).2.trans (a.flags.2.2 c).2⟩⟩
  marks j u := ⟨fun c => (b.marks j u).1 ((a.marks j u).1 c), fun c => (b.marks j u).2.1 ((a.marks j u).2.1 c), fun c =>
    ⟨((b.marks j u).2.2 ((a.marks j u).2.2 c).1).1, ((b.marks j u).2.2 ((a.marks j u).2.2 c).1).2.trans ((a.marks j u).2.2 c).2⟩⟩
theorem PartySlotGrow.name (h : PartySlot) : PartySlotGrow h h.name :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ _ => ⟨rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩, List.prefix_refl _, fun _ => rfl, ⟨fun _ => rfl, id, fun c => ⟨c, rfl⟩⟩,
    fun _ _ => ⟨id, id, fun c => ⟨c, rfl⟩⟩⟩
theorem PartySlotGrow.stage (a : PartySlotGrow h h') : stage h ≤ stage h' := by
  have a0 := db_ne a.sum; have a1 := a.ent_ne (k := 1); have a2 := a.ent_ne (k := 2)
  unfold Out.stage
  by_cases c0 : h.sum = none
  · rw [if_pos c0]; repeat' split
    all_goals omega
  rw [if_neg c0, if_neg (a0 c0)]
  by_cases c1 : h.ent 1 = none
  · rw [if_pos c1]; repeat' split
    all_goals omega
  rw [if_neg c1, if_neg (a1 c1)]
  by_cases c2 : h.ent 2 = none
  · rw [if_pos c2]; split <;> omega
  rw [if_neg c2, if_neg (a2 c2)]
theorem Grow.refl (D : PhaseCoord) : Grow D D :=
  ⟨fun _ => .refl _, fun _ _ => rfl, ⟨fun _ => rfl, fun _ => ⟨rfl, id⟩⟩, fun c => ⟨c, rfl⟩, id, id⟩
theorem Grow.ne (g : Grow D D') (c : D.C k ≠ none) : D'.C k ≠ none := db_ne (g.C k) c
theorem Grow.trans (a : Grow D D') (b : Grow D' D'') : Grow D D'' where
  partySlot i := (a.partySlot i).trans (b.partySlot i)
  C k c := (b.C k (a.ne c)).trans (a.C k c)
  chalIx := ⟨fun c => (b.chalIx.1 (a.chalIx.1 c ▸ c)).trans (a.chalIx.1 c), fun c =>
    have y := b.chalIx.2 (c.imp a.ne (.imp (fun p => by rw [(a.chalIx.2 c).1]; exact p) fun p => (a.chalIx.1 (by omega)).trans p))
    ⟨y.1.trans (a.chalIx.2 c).1, fun e => (a.chalIx.2 c).2 (y.2 e)⟩⟩
  flags := ⟨fun c => ⟨(b.flags.1 (a.flags.1 c).1).1, (b.flags.1 (a.flags.1 c).1).2.trans (a.flags.1 c).2⟩,
    fun c => b.flags.2.1 (a.flags.2.1 c), fun c => b.flags.2.2 (a.flags.2.2 c)⟩
theorem val_ne {y : FP} (e : val D k y ≠ []) : D.C k ≠ none := fun c => e (by unfold val; rw [c]; rfl)
theorem Grow.val (g : Grow D D') (c : D.C k ≠ none) : val D' k = val D k := by unfold Out.val; rw [g.C k c]
theorem Grow.val_one (g : Grow D D') {x y : FP} (c : Out.val D k y = [x]) : Out.val D' k y = [x] := by
  rw [g.val (val_ne (by rw [c]; nofun))]; exact c
theorem Grow.keyed (g : Grow D D') (c : keyed D h) : keyed D' h := by
  unfold Out.keyed at *; rw [g.chalIx.1 (by omega)]; exact c
theorem Grow.aim (g : Grow D D') (c : Aim s D j) : Aim s D' j := by
  refine ⟨g.ne c.1, ?_⟩
  rw [g.val c.1]
  exact c.2.imp_right fun e => by rw [g.chalIx.1 (by omega)]; exact e
theorem Grow.vtag (g : Grow D D') (c : (D.partySlot u).m1 ≠ none) : vtag s D' u i = vtag s D u i := by unfold Out.vtag; rw [(g.partySlot u).m1 c]
theorem Grow.etag (g : Grow D D') (c : (D.partySlot u).ent k ≠ none) : etag s D' k u i = etag s D k u i := by
  unfold Out.etag; rw [((g.partySlot u).ent k c).2]
theorem Grow.term (g : Grow D D') (c : (D.partySlot u).ent (2 + j) ≠ none) : term s D' i j u = term s D i j u := by
  unfold Out.term; rw [((g.partySlot u).ent _ c).1]
theorem Wf.down (w : Wf o s D) : ∀ j, D.C (2 + j) ≠ none → D.C 1 ≠ none
  | 0, c => (w.up.2 0 c).2.1
  | j + 1, c => w.down j (by have := (w.up.2 _ c).2.1; rwa [show 1 + (j + 1) = 2 + j by omega] at this)
theorem Wf.known (w : Wf o s D) (c : D.chalIx < 6) : D.C 0 ≠ none ∧ D.C 1 ≠ none ∧ D.C (2 + D.chalIx / 2) ≠ none ∧ D.chalIx / 2 < s.n := by
  have e : D.C (2 + D.chalIx / 2) ≠ none := by
    rcases w.chalIx with e | e | e | e
    · omega
    · omega
    · omega
    · exact val_ne (by rw [e.2]; nofun)
  exact ⟨(w.up.1 (w.down _ e)).1, w.down _ e, e, (w.up.2 _ e).1⟩
theorem db_asm (a : D'.chalIx = D.chalIx) (b : val D' 0 = val D 0) (c : D'.picks = D.picks) : asm o s D' = asm o s D := by
  unfold asm; rw [a, b, c]
theorem Grow.asm (g : Grow D D') (w : Wf o s D) (c : D.chalIx < 6) : asm o s D' = asm o s D :=
  db_asm (g.chalIx.1 (by omega)) (g.val (w.known c).1) (g.chalIx.2 (.inl (w.known c).2.1)).1
theorem Grow.seven (g : Grow D D') (c : D.C 1 ≠ none ∧ D.chalIx ≠ 7) : D'.C 1 ≠ none ∧ D'.chalIx ≠ 7 :=
  ⟨g.ne c.1, fun e => c.2 ((g.chalIx.2 (.inl c.1)).2 e)⟩
theorem PartySlotWf.mono (w : PartySlotWf s D i h) (g : Grow D D') : PartySlotWf s D' i h where
  chain := ⟨w.chain.1, w.chain.2.1, w.chain.2.2.1, fun c => ⟨(w.chain.2.2.2.1 c).1, g.ne (w.chain.2.2.2.1 c).2⟩,
    fun c => ⟨(w.chain.2.2.2.2 c).1, g.seven (w.chain.2.2.2.2 c).2⟩⟩
  deep j c := ⟨(w.deep j c).1, g.val_one (w.deep j c).2⟩
  keys j c := ⟨(w.keys j c).1, g.aim (w.keys j c).2.1, fun e => (w.keys j c).2.2 (by rw [← g.val (w.keys j c).2.1.1]; exact e)⟩
  z c := g.keyed (w.z c)
  opn := let ⟨a1, a2, a3, a4, a5, a6, a7⟩ := w.opn; ⟨a1, a2, a3, a4, a5, a6, fun c => ⟨g.keyed (a7 c).1, (a7 c).2⟩⟩
  last := let ⟨a1, a2, a3, a4, a5, a6⟩ := w.last
    ⟨a1, a2, a3, fun c => g.ne (a4 c), fun c => g.seven (a5 c), fun c => ⟨(a6 c).1, g.ne (a6 c).2⟩⟩
  gave u c := let ⟨a1, a2, a3, a4, a5, a6⟩ := w.gave u c
    ⟨a1, a2, fun c => db_ne (g.partySlot u).m1 (a3 c), fun c => (g.partySlot u).ent_ne (a4 c), fun c => (g.partySlot u).ent_ne (a5 c),
      fun c => ⟨(g.partySlot u).ent_ne (a6 c).1, (a6 c).2⟩⟩
  marks j u c := let ⟨a1, a2, a3, a4, a5⟩ := w.marks j u c; ⟨a1, a2, (g.partySlot u).ent_ne a3, a4, g.ne a5⟩
  said u := ⟨fun c => ⟨((w.said u).1 c).1, db_ne (g.partySlot u).m1 ((w.said u).1 c).2⟩, fun k l c =>
    let ⟨a1, a2, a3⟩ := (w.said u).2 k l c; ⟨a1, (g.partySlot u).ent_ne a2, g.ne a3⟩⟩
  shut := w.shut
  ended := ⟨fun c => ⟨g.keyed (w.ended.1 c).1, (w.ended.1 c).2⟩, fun c => (w.ended.2 c).imp g.flags.2.1
    (And.imp_right (Or.imp_right (And.imp_right (Or.imp_left fun d => (g.flags.1 d).1))))⟩
  lk := w.lk
theorem PartySlotWf.name (w : PartySlotWf s D i h) : PartySlotWf s D i h.name where
  chain := ⟨w.chain.1, w.chain.2.1, fun _ => .inr rfl, w.chain.2.2.2⟩
  deep := w.deep
  keys j c := ⟨(w.keys j c).1, (w.keys j c).2.1, fun _ => .inr rfl⟩
  z := w.z
  opn := ⟨w.opn.1, w.opn.2.1, fun _ => .inr (.inl rfl), w.opn.2.2.2⟩
  last := w.last
  gave := w.gave
  marks := w.marks
  said := w.said
  shut := nofun
  ended := ⟨w.ended.1, fun c => (w.ended.2 c).imp_right (And.imp_right (Or.imp_right (And.imp_right fun _ => .inr (.inr (.inr (.inr rfl))))))⟩
  lk := w.lk
theorem db_pm : ∀ p : Prop, ∀ [Decidable p], (if p then (1 : FP) else -1) ≠ 0 := fun p _ e => by
  have := Hon.g_one
  split at e <;> grind
/-- A party's slot with its last key takes no further one. -/
theorem Wf.keyed_stays (w' : Wf o s D') (g : Grow D D') (hi : i ∈ s.S) (c : keyed D (D.partySlot i)) :
    keyed D' (D'.partySlot i) ∧ (D'.partySlot i).keys = (D.partySlot i).keys := by
  have c' := g.keyed c
  have p := (g.partySlot i).keys
  have l : (D'.partySlot i).keys.length = (D.partySlot i).keys.length := Nat.le_antisymm (Nat.le_of_not_lt fun lt => by
    rw [c'.2] at lt
    have u := (w'.up.2 _ ((w'.partySlot i hi).keys _ lt).2.1.1).2.2.resolve_left (by omega)
    rw [show 1 + (D'.chalIx / 2 + 1) = 2 + D'.chalIx / 2 by omega] at u
    have := c'.1
    rcases w'.chalIx with e | e | e | e
    · omega
    · omega
    · omega
    · exact db_pm _ (List.cons.inj (e.2.symm.trans u)).1) p.length_le
  exact ⟨⟨c'.1, l.trans c'.2⟩, (p.eq_of_length l.symm).symm⟩
/-- Only the slots of parties and the end change. -/
theorem Wf.partySlots (w : Wf o s D) {F : Place → PartySlot} {x : Bool} (hx : D.over = true → x = true)
    (h1 : ∀ i ∈ s.S, PartySlotWf s { D with over := x } i (F i)) (h2 : ∀ i, PartySlotGrow (D.partySlot i) (F i)) :
    Wf o s { D with partySlot := F, over := x } ∧ Grow D { D with partySlot := F, over := x } :=
  ⟨⟨fun i hi => (h1 i hi).mono ⟨h2, fun _ _ => rfl, ⟨fun _ => rfl, fun _ => ⟨rfl, id⟩⟩, fun c => ⟨c, rfl⟩, id, id⟩, w.len, w.up, w.chalIx, w.picks,
    w.sig.imp_right fun ⟨a, b, z, e⟩ => ⟨a, b, z, e.trans (congrFun (db_asm rfl rfl rfl) z)⟩⟩,
    h2, fun _ _ => rfl, ⟨fun _ => rfl, fun _ => ⟨rfl, id⟩⟩, fun c => ⟨c, rfl⟩, hx, id⟩
theorem put_self : (D.put i h).partySlot i = h := if_pos rfl
theorem put_ne (ne : u ≠ i) : (D.put i h).partySlot u = D.partySlot u := if_neg ne
theorem db_grow (h2 : PartySlotGrow (D.partySlot i) h) (u : Place) : PartySlotGrow (D.partySlot u) ((D.put i h).partySlot u) := by
  by_cases e : u = i
  · rw [e, put_self]; exact h2
  · rw [put_ne e]; exact .refl _
theorem Wf.put (w : Wf o s D) (h1 : PartySlotWf s D i h) (h2 : PartySlotGrow (D.partySlot i) h) : Wf o s (D.put i h) ∧ Grow D (D.put i h) :=
  w.partySlots (F := (D.put i h).partySlot) (x := D.over) id (fun u hu => by
    by_cases e : u = i
    · rw [e, put_self]; exact h1
    · rw [put_ne e]; exact w.partySlot u hu) (db_grow h2)
theorem wf_init : Wf o s {} where
  partySlot i _ := ⟨⟨nofun, nofun, nofun, nofun, nofun⟩, nofun, nofun, nofun, ⟨by simp +decide, fun _ => ⟨rfl, rfl⟩, nofun, nofun, nofun, nofun, nofun⟩,
    ⟨.inl rfl, Nat.zero_le _, nofun, nofun, nofun, nofun⟩, nofun, nofun, fun _ => ⟨nofun, nofun⟩,
    fun _ _ => ⟨nofun, nofun, fun k _ e => absurd (show 0 = 3 + k from e) (by omega)⟩, ⟨nofun, nofun⟩, Nat.pow_pos (by decide)⟩
  len := nofun
  up := ⟨nofun, nofun⟩
  chalIx := .inl ⟨rfl, rfl⟩
  picks c := c.elim (absurd rfl) (·.elim (absurd rfl) nofun)
  sig := .inl rfl
end Threshold.Moulin.Out
