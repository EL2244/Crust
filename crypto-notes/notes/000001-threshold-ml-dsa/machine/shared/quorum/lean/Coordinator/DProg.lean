import Coordinator.DTake
import Coordinator.DAct
/-! Progress: what good holders have reached, and what a wave owes them. -/
namespace Threshold.Moulin.Out
open E2E hiding Head PartySlot
open MM hiding upd
open E2E.RO Fields Spec Classical
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable {o : Ops} {U : Setup} {s : Sheet} {hon : Place → Prop} {P : Place → Option SP} {V : Tru} {D D' D'' : PhaseCoord} {i u : Place}
  {h h' h'' : PartySlot} {X : List Place} {j k : Nat} {a : Bytes} {late : Bool}
variable {Z : List Place} {n : Nat}

def Reach (X : List Place) (D : PhaseCoord) (i : Place) (n : Nat) : Prop :=
  let h := D.partySlot i
  if n = 1 then h.m1 ≠ none else if n = 2 then h.sum ≠ none else if n = 3 then h.ent 1 ≠ none else if n = 4 then h.ent 2 ≠ none
  else if n ≤ 7 then keyed D h ∨ n - 5 < h.keys.length ∨ h.ent (2 + (n - 5)) ≠ none ∧ ∀ u ∈ X, u ≠ i → h.pass (n - 5) u = true
  else if n = 8 then keyed D h ∧ (h.z ≠ none ∨ D.done = true) else D.done = true ∧ h.sent = true
/-- The last call is the one that leads from n to n + 1. -/
def Told (X Z : List Place) (h : PartySlot) (i : Place) (n : Nat) : Prop :=
  if n = 0 then True else if n ≤ 3 then h.last = n + 1 ∧ ∀ u ∈ (if n = 1 then Z else X), u ≠ i → h.gave u = true
  else if n ≤ 6 then h.last = 5 ∧ h.chk = n - 4 ∧ ∀ u ∈ X, u ≠ i → h.pass (n - 4) u = true ∨ h.gave u = true else n = 7 ∧ h.sent = true
/-- More than 2f good holders X inside the set Z, a quorum for A, whose tags they have not denied. -/
structure Crew (s : Sheet) (hon : Place → Prop) (V : Tru) (X Z : List Place) (D : PhaseCoord) : Prop where
  good : X.Nodup ∧ 2 * s.f < X.length ∧ ∀ i ∈ X, i ∈ s.S ∧ hon i
  wide : Z.Nodup ∧ Z ⊆ s.S ∧ WideS s Z ∧ ∀ i ∈ X, ∀ u ∈ Z, (D.partySlot i).said 0 u = false
  prompt : ∀ i ∈ X, (D.partySlot i).late = false ∧ Few s V D i

theorem pg_named (t : True' o s hon V D) (hi : i ∈ s.S) (hh : hon i) : (D.partySlot i).named = false :=
  if c : V.act i then (t.partySlot i c).named else (t.idle i hi hh c).1
theorem pg_count {p : Place → Bool} (nd : X.Nodup) (hi : i ∈ X) {L : List Place} (e : ∀ u ∈ X, u ≠ i → u ∈ L ∧ p u = true) :
    X.length ≤ (L.filter p).length + 1 :=
  nd.length_le_of_subset (l₂ := i :: L.filter p) fun u hu => if c : u = i then c ▸ List.mem_cons_self else
    List.mem_cons_of_mem _ (List.mem_filter.2 (e u hu c))
theorem pg_wide {p : Place → Prop} (nd : Z.Nodup) (sub : Z ⊆ s.S) (w : WideS s Z) (e : ∀ u ∈ Z, u ≠ i → p u) : s.Wide i p := by
  have m : ∀ u ∈ Z, u ∈ s.S.filter fun j => j = i ∨ p j := fun u hu =>
    List.mem_filter.2 ⟨sub hu, decide_eq_true (if c : u = i then .inl c else .inr (e u hu c))⟩
  exact ⟨Nat.le_trans w.1 (nd.length_le_of_subset m), Nat.le_trans w.2 ((nd.sublist List.filter_sublist).length_le_of_subset fun u hu =>
    List.mem_filter.2 ⟨m u (List.mem_filter.1 hu).1, (List.mem_filter.1 hu).2⟩)⟩
theorem pg_some {α : Type} {x : Option α} (h : x ≠ none) : x.isSome = true := Option.isSome_iff_ne_none.2 h
theorem keyed_reach (w : PartySlotWf s D i (D.partySlot i)) (c : keyed D (D.partySlot i)) (hn : n ≤ 7) : Reach X D i n := by
  have a : (D.partySlot i).ent 2 ≠ none := (w.keys 0 (by rw [c.2]; omega)).1
  have b := (w.chain.2.2.2.2 a).1
  have d := (w.chain.2.2.2.1 b).1
  unfold Reach
  simp only [if_pos hn]
  repeat' split
  · exact w.chain.1 d
  · exact d
  · exact b
  · exact a
  · exact .inl c
theorem pg_ended (w : PartySlotWf s D i h) (ov : D.over = false) (l : h.late = false) (nm : h.named = false) (e : h.ended = true) :
    h.sent = true ∧ keyed D h ∧ (D.done = true ∨ h.z ≠ none ∨ h.opn = 6) := by
  rcases w.ended.2 e with c | ⟨-, ⟨-, c⟩ | ⟨a, c⟩⟩
  · rw [ov] at c; cases c
  · rw [l] at c; cases c
  · refine ⟨a, (w.ended.1 a).1, ?_⟩
    rw [l, nm] at c
    simpa using c
theorem Reach.mono (r : Reach X D i n) (w' : Wf o s D') (w : Wf o s D) (g : Grow D D') (hi : i ∈ s.S) : Reach X D' i n := by
  have q := g.partySlot i
  unfold Reach at r ⊢
  dsimp only at r ⊢
  repeat' split at r
  all_goals simp only [*, if_true, if_false]
  · rw [q.m1 r]; exact r
  · rw [q.sum r]; exact r
  · rw [(q.ent _ r).1]; exact r
  · rw [(q.ent _ r).1]; exact r
  · exact r.imp (fun c => (w'.keyed_stays g hi c).1) (.imp (fun c => Nat.lt_of_lt_of_le c q.keys.length_le)
      fun c => ⟨by rw [(q.ent _ c.1).1]; exact c.1, fun u a b => (q.marks _ u).1 (c.2 u a b)⟩)
  · exact ⟨(w'.keyed_stays g hi r.1).1, r.2.imp (fun c => by rw [q.z c]; exact c) fun c => (g.flags.1 c).1⟩
  · exact ⟨(g.flags.1 r.1).1, by rw [(q.flags.2.2 ((w.partySlot i hi).ended.1 r.2).2).2]; exact r.2⟩
theorem Told.mono (r : Told X Z h i n) (e : h'.last = h.last ∧ h'.chk = h.chk ∧ h'.gave = h.gave ∧ (h.sent = true → h'.sent = true))
    (p : ∀ j u, h.pass j u = true → h'.pass j u = true) : Told X Z h' i n := by
  unfold Told at r ⊢
  rw [e.1, e.2.1, e.2.2.1]
  by_cases a : n = 0
  · rw [if_pos a]; trivial
  rw [if_neg a] at r ⊢
  by_cases b : n ≤ 3
  · rw [if_pos b] at r ⊢; exact r
  rw [if_neg b] at r ⊢
  by_cases c : n ≤ 6
  · rw [if_pos c] at r ⊢; exact ⟨r.1, r.2.1, fun u x y => (r.2.2 u x y).imp_left (p _ u)⟩
  · rw [if_neg c] at r ⊢; exact ⟨r.1, e.2.2.2 r.2⟩
/-- No ticket stands on a term of an active holder. -/
theorem pg_tick (F : Face o U s hon P V) (w : Wf o s D) (t : True' o s hon V D) (hi : i ∈ s.S ∧ hon i) (hu : u ∈ s.S ∧ hon u) :
    (D.partySlot i).said (3 + j) u = false := by
  refine Bool.eq_false_iff.2 fun c => ?_
  obtain ⟨a, -, b, d, e⟩ := (w.partySlot i hi.1).marks j u (.inr c)
  have ai := t.act w hi.1 hi.2 (.inr (.inl ⟨_, d⟩))
  have au := t.act w hu.1 hu.2 (.inr (.inl ⟨_, b⟩))
  obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 b
  refine ((t.partySlot i ai).tick j u c).1 ?_
  rw [term_eq, hx, ((t.partySlot u au).ent _ x hx).1]
  exact (F.c.row i ai j (w.up.2 j e).1).2.2.2.1 u a au
theorem pg_deny (F : Face o U s hon P V) (w : Wf o s D) (t : True' o s hon V D) (ai : V.act i) (hu : u ∈ s.S ∧ hon u) :
    (D.partySlot i).said 0 u = false := by
  refine Bool.eq_false_iff.2 fun c => ?_
  obtain ⟨a, b⟩ := ((w.partySlot i (F.a.act i ai).1).said u).1 c
  have au := t.act w hu.1 hu.2 (.inl b)
  obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 b
  refine (t.partySlot i ai).deny u c ?_
  rw [vtag, hx, (t.partySlot u au).m1 x hx]
  exact ((F.a.m1 i ai).2.2 u a au).1
theorem pg_pick (F : Face o U s hon P V) (w : Wf o s D) (t : True' o s hon V D) (cl : Closed D X) (ns : ¬ Stop s D) (hi : i ∈ X)
    (c : (D.partySlot i).last = 3) : V.L ≠ none := t.pair F w ((cl.pick i hi c).resolve_left fun e => by
  have := w.chalIx
  exact ns (.inr ⟨by rcases this with c | c | c | c <;> first | exact c.2.1 | omega, F.sheet.n.2.2 _ (by omega)⟩))
/-- **The call that was told has been answered.** -/
theorem told_reach (F : Face o U s hon P V) (w : Wf o s D) (t : True' o s hon V D) (C : Crew s hon V X Z D) (ov : D.over = false) (hi : i ∈ X)
    (id : (D.partySlot i).opn = 0 ∨ D.done = true ∧ (D.partySlot i).ended = true) (pk : (D.partySlot i).last = 3 → V.L ≠ none)
    (r : Told X Z (D.partySlot i) i n) : Reach X D i (n + 1) := by
  have m := C.good.2.2 i hi
  have q := w.partySlot i m.1
  have nm := pg_named t m.1 m.2
  have lt := (C.prompt i hi).1
  have n7 : n ≤ 7 := by
    unfold Told at r
    repeat' split at r
    all_goals omega
  by_cases e : (D.partySlot i).ended = true
  · obtain ⟨-, b, c⟩ := pg_ended q ov lt nm e
    by_cases z : n = 7
    · subst z
      refine ⟨b, ?_⟩
      rcases id with id | id
      · rw [id] at c; exact c.elim .inr fun c => .inl (c.resolve_right nofun)
      · exact .inr id.1
    · exact keyed_reach q b (by omega)
  have op : (D.partySlot i).opn = 0 := id.resolve_right fun c => e c.2
  have sh := q.shut nm lt
  have echo : ∀ k, k < 2 → (D.partySlot i).last = 3 + k → (∀ u ∈ X, u ≠ i → (D.partySlot i).gave u = true) → (D.partySlot i).ent (1 + k) ≠ none := fun k hk a b c => by
    have y := (C.prompt i hi).2 k hk fun z => pk (by omega)
    rw [sh.2.2 k hk a (by omega) c] at y
    have st := q.last.2.1
    have ai : V.act i := t.act w m.1 m.2 (.inl (q.chain.1 fun x => by unfold stage at st; rw [if_pos x] at st; omega))
    have := pg_count (p := fun u => decide ((D.partySlot i).gave u = true ∧ etag s D k u i = V.et k u i)) (L := s.peers i) C.good.1 hi fun u hu ne => by
      obtain ⟨g1, -, -, g3, g4, -⟩ := q.gave u (b u hu ne)
      have en : (D.partySlot u).ent k ≠ none := by
        obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
        · exact g3 a
        · exact g4 a
      have au := t.act w (C.good.2.2 u hu).1 (C.good.2.2 u hu).2 (.inr (.inl ⟨_, en⟩))
      obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 en
      refine ⟨g1, decide_eq_true ⟨b u hu ne, ?_⟩⟩
      rw [etag, ((t.partySlot u au).ent _ x hx).2.1 hk]
      exact ((F.a.m1 i ai).2.2 u g1 au).2 k hk
    have := C.good.2.1
    omega
  obtain rfl | rfl | rfl | rfl | z | rfl : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ (4 ≤ n ∧ n ≤ 6) ∨ n = 7 := by omega
  · have := q.opn.2.2.1 (by omega)
    rw [nm, lt] at this
    exact this.resolve_right (by simp)
  · exact fun c => sh.1 r.1 (by omega) c (pg_wide C.wide.1 C.wide.2.1 C.wide.2.2.1 fun u hu ne => ⟨r.2 u hu ne, C.wide.2.2.2 i hi u hu⟩)
  · exact echo 0 (by omega) r.1 r.2
  · exact echo 1 (by omega) r.1 r.2
  · unfold Told at r
    rw [if_neg (by omega), if_neg (by omega), if_pos z.2] at r
    unfold Reach
    dsimp only
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega), show n + 1 - 5 = n - 4 by omega, ← r.2.1]
    refine .inr (.inr ⟨(q.last.2.2.2.2.2 r.1).1, fun u hu ne => (r.2.2 u hu ne).elim (fun c => r.2.1 ▸ c) fun c => ?_⟩)
    exact (sh.2.1 r.1 (by omega) u c).resolve_right (by rw [pg_tick F w t m (C.good.2.2 u hu)]; nofun)
  · exact absurd (q.ended.1 r.2).2 e
end Threshold.Moulin.Out
