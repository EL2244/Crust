import Coordinator.DWave
/-! The count of waves. -/
namespace Threshold.Moulin.Out
open E2E hiding Head PartySlot
open MM hiding upd
open E2E.RO Fields Spec Classical
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable {o : Ops} {U : Setup} {s : Sheet} {hon : Place → Prop} {P : Place → Option SP} {V : Tru} {D D' D'' : PhaseCoord} {i u : Place}
  {h h' h'' : PartySlot} {X : List Place} {j k : Nat} {a : Bytes} {late : Bool}
variable {Z : List Place} {n : Nat}

def Bar (X Z : List Place) (D : PhaseCoord) (n : Nat) : Prop := ∀ i ∈ X, Reach X D i (n + 1) ∨ Told X Z (D.partySlot i) i n
def Won (s : Sheet) (X : List Place) (D : PhaseCoord) : Prop := D.done = true ∧ (back s.I D.chalIx = [] ∨ ∀ i ∈ X, (D.partySlot i).sent = true)
theorem Bar.mono (b : Bar X Z D n) (w : Wf o s D) (w' : Wf o s D') (g : Grow D D') (xs : X ⊆ s.S)
    (e : ∀ i ∈ X, (D'.partySlot i).last = (D.partySlot i).last ∧ (D'.partySlot i).chk = (D.partySlot i).chk ∧ (D'.partySlot i).gave = (D.partySlot i).gave) : Bar X Z D' n :=
  fun i hi => (b i hi).imp (fun r => r.mono w' w g (xs hi)) fun r => r.mono ⟨(e i hi).1, (e i hi).2.1, (e i hi).2.2, fun c => by
    rw [((g.partySlot i).flags.2.2 ((w.partySlot i (xs hi)).ended.1 c).2).2]; exact c⟩ fun j u => ((g.partySlot i).marks j u).1
theorem Won.mono (b : Won s X D) (w : Wf o s D) (g : Grow D D') (xs : X ⊆ s.S) : Won s X D' := by
  have lt : D.chalIx < 8 := by have := b.1; rcases w.chalIx with c | c | c | c <;> first | omega | (rw [c.2] at this; cases this)
  exact ⟨(g.flags.1 b.1).1, b.2.imp (fun c => by rw [g.chalIx.1 lt]; exact c) fun c i hi => by
    rw [((g.partySlot i).flags.2.2 ((w.partySlot i (xs hi)).ended.1 (c i hi)).2).2]; exact c i hi⟩
theorem Bar.won (b : Bar X Z D 8) (ne : 0 < X.length) : D.done = true ∧ ∀ i ∈ X, (D.partySlot i).sent = true := by
  have a : ∀ i ∈ X, D.done = true ∧ (D.partySlot i).sent = true := fun i hi => (b i hi).resolve_right fun c => absurd c.1 (by omega)
  obtain ⟨i, hi⟩ := List.exists_mem_of_length_pos ne
  exact ⟨(a i hi).1, fun u hu => (a u hu).2⟩
theorem Acted.done (e : Acted s D D' late) : D'.done = D.done ∧ D'.chalIx = D.chalIx ∧ D'.lates = D.lates := by
  rw [e.same.1]; exact ⟨rfl, rfl, rfl⟩
section
variable (F : Face o U s hon P V) (w : Wf o s D) (t : True' o s hon V D) (C : Crew s hon V X Z D) (ov : D.over = false) (e : Acted s D D' late)
include F w t C ov e
theorem bar_keep (cl : Closed D X) (b : Bar X Z D n) : Bar X Z D' n := fun i hi => by
  have m := C.good.2.2 i hi
  obtain ⟨w', g⟩ := e.wf F.sheet w ov
  refine (b i hi).elim (fun r => .inl (r.mono w' w g m.1)) fun r => ?_
  have tn := e.turn i m.1
  have go := fun (v : D'.over = false) c => Reach.mono (told_reach F w t C ov hi (.inl c)
    (pg_pick F w t cl (fun y => by rw [e.ends (.inl y)] at v; cases v) hi) r) w' w g m.1
  generalize D'.partySlot i = h' at tn ⊢
  cases tn with
  | stay => exact .inr r
  | ring v d => exact .inl (go v d.1)
  | ask => exact .inr (r.mono ⟨rfl, rfl, rfl, fun _ => rfl⟩ fun _ _ c => c)
  | give => exact .inr (r.mono ⟨rfl, rfl, rfl, fun _ => rfl⟩ fun _ _ c => c)
  | shut _ _ _ d => exact .inr (r.mono ⟨rfl, rfl, rfl, fun c => by rw [((w.partySlot i m.1).ended.1 c).2] at d; cases d⟩ fun _ _ c => c)
variable (cl : Closed D X) (hz : X ⊆ Z ∧ ∀ u ∈ Z, (D.partySlot u).named = false ∧ (D.partySlot u).late = false)
include cl hz
omit e cl F t in
theorem gl_rest (z : ∀ u ∈ Z, ¬ waits D (D.partySlot u)) :
    (∀ i ∈ X, (D.partySlot i).opn = 0 ∨ D.done = true ∧ (D.partySlot i).ended = true) ∧ ∀ u ∈ Z, (D.partySlot u).m1 ≠ none := by
  have a : ∀ i ∈ Z, (D.partySlot i).opn = 0 ∨ D.done = true ∧ (D.partySlot i).ended = true := fun i hi => Classical.or_iff_not_imp_left.2 fun c =>
    Classical.byContradiction fun y => z i hi ⟨c, by simp [(hz.2 i hi).1], y⟩
  refine ⟨fun i hi => a i (hz.1 hi), fun u hu => ?_⟩
  have q := w.partySlot u (C.wide.2.1 hu)
  have := q.opn.2.2.1 (by
    rcases a u hu with c | c
    · omega
    · have := (q.ended.2 c.2).resolve_left (by rw [ov]; nofun); omega)
  rw [(hz.2 u hu).1, (hz.2 u hu).2] at this
  exact this.resolve_right (by simp)
theorem bar_step (go : D'.over = false) (z : ∀ u ∈ Z, ¬ waits D (D.partySlot u)) (hn : n ≤ 7) (b : Bar X Z D n) : Bar X Z D' (n + 1) := fun i hi => by
  have m := C.good.2.2 i hi
  obtain ⟨w', g⟩ := e.wf F.sheet w ov
  obtain ⟨id, z1⟩ := gl_rest w C ov hz z
  have ns : ¬ Stop s D := fun c => by rw [e.ends (.inl c)] at go; cases go
  refine (wave F w t C cl ns ov id (n := n + 1) (by omega) (fun u hu => (b u hu).elim (fun c => c) (told_reach F w t C ov hu (id u hu) (pg_pick F w t cl ns hu)))
    (fun _ => z1) hi).elim (fun r => .inl (r.mono w' w g m.1)) fun r => ?_
  have tn := e.turn i m.1
  unfold Owed at r
  by_cases c : n + 1 ≤ 6
  · rw [if_pos c] at r
    refine .inr ?_
    generalize D'.partySlot i = h' at tn
    cases tn with
    | stay _ d => exact absurd r.1 (d go)
    | ring => exact r.2
    | ask _ d | give d => exact absurd d r.1.2.2.2.2.1
    | shut d => rw [go] at d; cases d
  rw [if_neg c] at r
  obtain ⟨r1, r2, r3, r4⟩ := r
  have en : (D'.partySlot i).ended = true := e.free (by split at r4; exact .inr r4.2.2; exact .inl r4) i m.1 r1 (hz.2 i (hz.1 hi)).1 (hz.2 i (hz.1 hi)).2 r3
    (by split at r4; exact .inr r4.2.1; exact .inl r4)
  have st : (D'.partySlot i).sent = true := by
    generalize D'.partySlot i = h' at tn en
    cases tn with
    | stay | ring => rw [r2] at en; cases en
    | ask | give => rfl
    | shut _ d => exact absurd r1 d
  obtain rfl | rfl : n = 6 ∨ n = 7 := by omega
  · exact .inr ⟨rfl, st⟩
  · exact .inl ⟨e.done.1.trans r4, st⟩
theorem bar_end (go : D'.over = true) (z : late = true → ¬ Stop s D → ∀ u ∈ Z, ¬ waits D (D.partySlot u)) (b : 9 ≤ D.lates → Bar X Z D 8) :
    Won s X D' := by
  obtain ⟨w', g⟩ := e.wf F.sheet w ov
  have xs : X ⊆ s.S := fun u hu => (C.good.2.2 u hu).1
  have ne : 0 < X.length := by have := C.good.2.1; omega
  by_cases ns : Stop s D
  · exact Won.mono ((ns.resolve_left (by rw [t.chalIx.1]; nofun)).imp_right .inl) w g xs
  rcases (e.why go).resolve_left ns with c | ⟨c, no⟩
  · exact Won.mono (((b c).won ne).imp_right .inr) w g xs
  obtain ⟨id, z1⟩ := gl_rest w C ov hz (c.elim (z · ns) fun c u hu => c u (C.wide.2.1 hu))
  have up : ∀ n, n ≤ 7 → ∀ i ∈ X, Reach X D i (n + 1) := fun n => by
    induction n with
    | zero => exact fun _ i hi => z1 i (hz.1 hi)
    | succ n ih =>
      refine fun hn i hi => (wave F w t C cl ns ov id (by omega) (ih (by omega)) (fun _ => z1) hi).resolve_right fun r => ?_
      unfold Owed at r
      by_cases c : n + 1 ≤ 6
      · rw [if_pos c] at r; exact (no i (xs hi)).1 r.1
      rw [if_neg c, if_pos (by omega)] at r
      rcases (no i (xs hi)).2 r.1 (hz.2 i (hz.1 hi)).1 (hz.2 i (hz.1 hi)).2 r.2.1 r.2.2.1 with y | y
      · rw [r.2.2.2.1] at y; cases y
      · exact y r.2.2.2.2.1
  refine ⟨e.done.1.trans (Classical.byContradiction fun c => c (cl.z fun u hu => (up 7 (by omega) u hu).2.resolve_right c)), .inr fun i hi => ?_⟩
  have tn := e.turn i (xs hi)
  have nm := hz.2 i (hz.1 hi)
  generalize D'.partySlot i = h' at tn
  cases tn with
  | stay d => exact (pg_ended (w.partySlot i (xs hi)) ov nm.2 nm.1 ((d go).resolve_right (by rw [nm.1]; nofun))).1
  | ring d | ask d => exact absurd (go.symm.trans d) nofun
  | give => rfl
  | shut _ d => exact absurd (up 7 (by omega) i hi).1 d
end
/-- If all holders have their keys, the phase is over. -/
theorem all_over (hs : SOk s) (w : Wf o s D) (ov : D.over = false) (q : Quiet D) (e : Acted s D D' late) (d : D'.done = true)
    (a : ∀ i ∈ s.S, (D'.partySlot i).sent = true) : D'.over = true := by
  refine Classical.byContradiction fun c => ?_
  rcases e.goes (Bool.eq_false_iff.2 c) with ⟨i, hi, b⟩ | ⟨i, hi, b⟩
  · have tn := e.turn i hi
    have st := a i hi
    have := q i
    generalize D'.partySlot i = h' at tn st b
    cases tn with
    | stay => omega
    | ring _ y => exact y.2.2.2.2.1 ((w.partySlot i hi).ended.1 st).1
    | ask _ _ _ _ _ _ y => rw [e.done.1, y] at d; cases d
    | give | shut => exact absurd b.2 (by simp)
  · exact b.2.2 ⟨d, (((e.wf hs w ov).1.partySlot i hi).ended.1 (a i hi)).2⟩
end Threshold.Moulin.Out
