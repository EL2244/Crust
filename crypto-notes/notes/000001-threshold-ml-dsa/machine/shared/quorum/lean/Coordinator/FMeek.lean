import Coordinator.FOwes
/-! The count of waves for a holder that owes no claim. -/
namespace Threshold.Moulin.Out.F
open E2E hiding Head PartySlot
open MM hiding upd
open E2E.RO Fields Spec Classical
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable {o : Ops} {U : Setup} {s : Sheet} {hon : Place → Prop} {P : Place → Option SP} {V : Tru} {D D' : PhaseCoord} {i u : Place} {X Z : List Place}
  {j k n : Nat} {a : Bytes} {late : Bool} {b : Bat}

def BarI (X Z : List Place) (D : PhaseCoord) (i : Place) (n : Nat) : Prop := Reach X D i (n + 1) ∨ Told X Z (D.partySlot i) i n
theorem BarI.mono (b : BarI X Z D i n) (w : Wf o s D) (w' : Wf o s D') (g : Grow D D') (hi : i ∈ s.S)
    (e : (D'.partySlot i).last = (D.partySlot i).last ∧ (D'.partySlot i).chk = (D.partySlot i).chk ∧ (D'.partySlot i).gave = (D.partySlot i).gave) : BarI X Z D' i n :=
  b.imp (fun r => r.mono w' w g hi) fun r => r.mono ⟨e.1, e.2.1, e.2.2, fun c => by
    rw [((g.partySlot i).flags.2.2 ((w.partySlot i hi).ended.1 c).2).2]; exact c⟩ fun j u => ((g.partySlot i).marks j u).1
theorem tm_idle (nm : (D.partySlot i).named = false) (z : ¬ waits D (D.partySlot i)) : (D.partySlot i).opn = 0 ∨ D.done = true ∧ (D.partySlot i).ended = true :=
  Classical.or_iff_not_imp_left.2 fun c => Classical.byContradiction fun y => z ⟨c, by simp [nm], y⟩
theorem tm_count {p : Place → Bool} (nd : X.Nodup) {L : List Place} (e : ∀ u ∈ X, u ∈ L ∧ p u = true) : X.length ≤ (L.filter p).length :=
  nd.length_le_of_subset fun u hu => List.mem_filter.2 (e u hu)
variable (F : Face o U s hon P V) (w : Wf o s D) (t : True' o s hon V D) (C : Crew s hon V X Z D) (ov : D.over = false) (e : Acted s D D' late)
  (hz : X ⊆ Z ∧ ∀ u ∈ Z, (D.partySlot u).named = false ∧ (D.partySlot u).late = false) (hi : i ∈ Z ∧ i ∉ X) (no : ¬ Owes X Z (D.partySlot i))
include F w t C ov e hz hi no
omit F t e in
theorem tm_told (hn : n ≤ 6) (id : (D.partySlot i).opn = 0 ∨ D.done = true ∧ (D.partySlot i).ended = true) (r : Told X Z (D.partySlot i) i n) :
    Reach X D i (n + 1) := by
  have q := w.partySlot i (C.wide.2.1 hi.1)
  obtain ⟨nm, lt⟩ := hz.2 i hi.1
  have ne : ∀ u ∈ X, u ≠ i := fun u hu c => hi.2 (c ▸ hu)
  by_cases e : (D.partySlot i).ended = true
  · exact keyed_reach q (pg_ended q ov lt nm e).2.1 (by omega)
  have op : (D.partySlot i).opn = 0 := id.resolve_right fun c => e c.2
  have sh := q.shut nm lt
  have echo : ∀ k, k < 2 → (D.partySlot i).last = 3 + k → (∀ u ∈ X, u ≠ i → (D.partySlot i).gave u = true) → (D.partySlot i).ent (1 + k) ≠ none :=
    fun k hk a b c => no (.inr ⟨k, hk, fun u hu => ⟨by rw [sh.2.2 k hk a (by omega) c]; exact b u hu (ne u hu), fun _ => b u hu (ne u hu)⟩⟩)
  obtain rfl | rfl | rfl | rfl | z : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ 4 ≤ n := by omega
  · have := q.opn.2.2.1 (by omega)
    rw [nm, lt] at this
    exact this.resolve_right (by simp)
  · exact fun c => sh.1 r.1 (by omega) c (pg_wide C.wide.1 C.wide.2.1 C.wide.2.2.1 fun u hu y =>
      ⟨r.2 u hu y, Bool.eq_false_iff.2 fun v => no (.inl ⟨u, hu, .inl v⟩)⟩)
  · exact echo 0 (by omega) r.1 r.2
  · exact echo 1 (by omega) r.1 r.2
  · unfold Told at r
    rw [if_neg (by omega), if_neg (by omega), if_pos hn] at r
    unfold Reach
    dsimp only
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega), show n + 1 - 5 = n - 4 by omega, ← r.2.1]
    refine .inr (.inr ⟨(q.last.2.2.2.2.2 r.1).1, fun u hu y => (r.2.2 u hu y).elim (fun c => r.2.1 ▸ c) fun c => ?_⟩)
    exact (sh.2.1 r.1 (by omega) u c).resolve_right fun v => no (.inl ⟨u, hz.1 hu, .inr ⟨_, v⟩⟩)
theorem bari_keep (hn : n ≤ 6) (b : BarI X Z D i n) : BarI X Z D' i n := by
  have m := C.wide.2.1 hi.1
  have _ := t
  obtain ⟨w', g⟩ := e.wf F.sheet w ov
  refine b.elim (fun r => .inl (r.mono w' w g m)) fun r => ?_
  have tn := e.turn i m
  have go := fun c => Reach.mono (tm_told w C ov hz hi no hn (.inl c) r) w' w g m
  unfold BarI
  generalize D'.partySlot i = h' at tn ⊢
  cases tn with
  | stay => exact .inr r
  | ring _ d => exact .inl (go d.1)
  | ask => exact .inr (r.mono ⟨rfl, rfl, rfl, fun _ => rfl⟩ fun _ _ c => c)
  | give => exact .inr (r.mono ⟨rfl, rfl, rfl, fun _ => rfl⟩ fun _ _ c => c)
  | shut _ _ _ d => exact .inr (r.mono ⟨rfl, rfl, rfl, fun c => by rw [((w.partySlot i m).ended.1 c).2] at d; cases d⟩ fun _ _ c => c)
variable (cl : Closed D X) (rs : RowShut X D i)
include cl rs
omit t ov e no cl in
theorem tm_level (ns : ¬ Stop s D) (hj : j ≤ 3) (r : Reach X D i (4 + j)) : keyed D (D.partySlot i) ∨ (D.partySlot i).ent (2 + j) ≠ none := by
  have q := w.partySlot i (C.wide.2.1 hi.1)
  have nm := (hz.2 i hi.1).1
  cases j with
  | zero => exact .inr r
  | succ j =>
  unfold Reach at r
  dsimp only at r
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega), show 4 + (j + 1) - 5 = j by omega] at r
  have lt : keyed D (D.partySlot i) ∨ j < (D.partySlot i).keys.length := by
    rcases r with r | r | r
    · exact .inl r
    · exact .inr r
    obtain ⟨u, hu⟩ := List.exists_mem_of_length_pos (l := X) (by have := C.good.2.1; omega)
    exact .inr (((rs j (q.marks j u (.inl (r.2 u hu fun c => hi.2 (c ▸ hu)))).2.2.2.2 r.1 r.2).resolve_left
      (by rw [nm]; nofun)).resolve_left (wv_chalIx F.sheet w ns))
  refine lt.elim .inl fun lt => ?_
  by_cases e : j + 1 < (D.partySlot i).keys.length
  · exact .inr (q.keys _ e).1
  obtain ⟨-, ⟨-, a | a⟩, b⟩ := q.keys j lt
  · refine .inr ?_
    rw [show 2 + (j + 1) = 3 + j by omega]
    exact (b a.1).resolve_right (by rw [nm]; nofun)
  · exact .inl ⟨a.2.1, by omega⟩
omit e in
theorem tm_wave (ns : ¬ Stop s D) (id : (D.partySlot i).opn = 0 ∨ D.done = true ∧ (D.partySlot i).ended = true) (hn : 1 ≤ n ∧ n ≤ 6)
    (r : ∀ u ∈ X, Reach X D u n) (ri : Reach X D i n) (z : ∀ u ∈ Z, (D.partySlot u).m1 ≠ none) : Reach X D i (n + 1) ∨ Owed s X Z D i n := by
  refine Classical.or_iff_not_imp_left.2 fun nr => ?_
  have q := w.partySlot i (C.wide.2.1 hi.1)
  have nm : ∀ u ∈ X, (D.partySlot u).named = false := fun u hu => (hz.2 u (hz.1 hu)).1
  obtain ⟨ni, lt⟩ := hz.2 i hi.1
  have ne : ∀ u ∈ X, u ≠ i := fun u hu c => hi.2 (c ▸ hu)
  have big := C.good.2.1
  have tr := fun x => nr (tm_told w C ov hz hi no hn.2 id x)
  have nk : ¬ keyed D (D.partySlot i) := fun b => nr (keyed_reach q b (by omega))
  have en : (D.partySlot i).ended = false := Bool.eq_false_iff.2 fun e => nk (pg_ended q ov lt ni e).2.1
  have op : (D.partySlot i).opn = 0 := id.resolve_right fun c => by rw [en] at c; cases c.2
  have pe : ∀ {L : List Place}, L ⊆ s.S → ∀ u ∈ L, u ≠ i → u ∈ s.peers i := fun a u b c => mem_peers.2 ⟨a b, c⟩
  have xs : X ⊆ s.S := fun u hu => (C.good.2.2 u hu).1
  have low : n ≤ 3 → stage (D.partySlot i) = n + 1 → (∀ u ∈ (if n = 1 then Z else X), u ≠ i → offer s D i u = true) →
      (n ≠ 1 → D.C (n + 1 - 3) ≠ none) → Owed s X Z D i n := fun a st off kn => by
    unfold Owed Told
    rw [if_pos (by omega), if_neg (by omega), if_pos a]
    refine ⟨⟨op, by simp [ni], by simp [lt], by simp [en], nk, ?_⟩, st, off⟩
    rw [st, if_neg (by omega)]
    refine ⟨Classical.byContradiction fun c => tr ?_, ?_⟩
    · unfold Told
      rw [if_neg (by omega), if_pos a]
      exact ⟨Classical.byContradiction fun y => c (.inl y), fun u x y => Classical.byContradiction fun v => c (.inr ⟨u, off u x y, v⟩)⟩
    · split
      · rw [if_pos (by omega)] at off
        exact pg_wide C.wide.1 C.wide.2.1 C.wide.2.2.1 off
      · rw [if_neg (by omega)] at off
        have := tm_count (p := offer s D i) (L := s.S) C.good.1 fun u x => ⟨xs x, off u x (ne u x)⟩
        exact ⟨pg_some (kn (by omega)), by omega⟩
  obtain rfl | rfl | rfl | ⟨j, hj, rfl⟩ : n = 1 ∨ n = 2 ∨ n = 3 ∨ ∃ j, j ≤ 2 ∧ n = 4 + j := by
    by_cases c : 4 ≤ n
    · exact .inr (.inr (.inr ⟨n - 4, by omega, by omega⟩))
    · have : n = 1 ∨ n = 2 ∨ n = 3 := by omega
      rcases this with c | c | c <;> simp [c]
  · have st : stage (D.partySlot i) = 2 := if_pos (Classical.byContradiction nr)
    exact low (by omega) st (fun u x y => by
      unfold offer; simp only [st, if_true]; exact decide_eq_true ⟨pe C.wide.2.1 u x y, pg_some (z u x)⟩) fun c => absurd rfl c
  · have e0 : ∀ u ∈ X, (D.partySlot u).ent 0 ≠ none := fun u hu =>
      ((w.partySlot u (xs hu)).chain.2.2.1 (r u hu)).resolve_right (by rw [nm u hu]; nofun)
    have st : stage (D.partySlot i) = 3 := (if_neg ri).trans (if_pos (Classical.byContradiction nr))
    exact low (by omega) st (fun u x y => by
      unfold offer; refine decide_eq_true ⟨pe xs u x y, ?_⟩
      rw [st, if_neg (by omega), if_neg (by omega)]; exact decide_eq_true ⟨by simp [nm u x], pg_some (e0 u x)⟩) fun _ => cl.zero e0
  · have st : stage (D.partySlot i) = 4 := (if_neg (q.chain.2.2.2.1 ri).1).trans ((if_neg ri).trans (if_pos (Classical.byContradiction nr)))
    exact low (by omega) st (fun u x y => by
      unfold offer; refine decide_eq_true ⟨pe xs u x y, ?_⟩
      rw [st, if_neg (by omega), if_neg (by omega)]; exact decide_eq_true ⟨by simp [nm u x], pg_some (r u x)⟩) fun _ => cl.one r
  · have lv := fun u hu => wv_level F w t C cl ns (j := j) (i := u) (by omega) hu (r u hu)
    have ei := (tm_level F w C hz hi rs ns (by omega) ri).resolve_left nk
    unfold Reach at nr
    dsimp only at nr
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega), show 4 + j + 1 - 5 = j by omega] at nr
    have ln : (D.partySlot i).keys.length = j := by
      have : ¬ j < (D.partySlot i).keys.length := fun c => nr (.inr (.inl c))
      cases j with
      | zero => omega
      | succ j => have := (q.deep j (by rw [show 3 + j = 2 + (j + 1) by omega]; exact ei)).1; omega
    have below : ∀ v, v ≤ j → (D.partySlot i).ent (2 + v) ≠ none := fun v a => if c : v = j then c ▸ ei else (q.keys v (by omega)).1
    have all : ∀ u ∈ X, (D.partySlot u).ent (2 + j) ≠ none := fun u hu => (lv u hu).elim (fun c => ((w.partySlot u (xs hu)).keys j (by
      refine Classical.byContradiction fun y => wv_sign w c.1 (q.deep _ ?_).2
      rw [show 3 + D.chalIx / 2 = 2 + (D.chalIx / 2 + 1) by omega]
      exact below _ (by have := c.2; omega))).1) fun c => c
    have e2 : (D.partySlot i).ent 2 ≠ none := below 0 (by omega)
    have e1 := (q.chain.2.2.2.2 e2).1
    have st : stage (D.partySlot i) = 5 := (if_neg (q.chain.2.2.2.1 e1).1).trans ((if_neg e1).trans (if_neg e2))
    have gv : ∀ u ∈ X, u ≠ i → gives D i j u := fun u x y =>
      ⟨y, ⟨by simp [nm u x], pg_some (all u x)⟩, fun v => no (.inl ⟨u, hz.1 x, .inr ⟨j, v⟩⟩)⟩
    have off : ∀ u ∈ X, u ≠ i → (D.partySlot i).pass j u = true ∨ offer s D i u = true := fun u x y => Classical.or_iff_not_imp_left.2 fun v => by
      unfold offer; refine decide_eq_true ⟨pe xs u x y, ?_⟩
      rw [st, ln, if_neg (by omega), if_pos rfl]; exact decide_eq_true ⟨gv u x y, v⟩
    unfold Owed Told
    rw [if_pos (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega), show 4 + j - 4 = j by omega]
    refine ⟨⟨op, by simp [ni], by simp [lt], by simp [en], nk, ?_⟩, st, ln, off⟩
    rw [if_pos st, ln]
    refine ⟨pg_some (cl.bit j all), Classical.byContradiction fun c => nr (.inr (.inr ⟨ei, fun u x y => (off u x y).resolve_right fun v =>
      c (List.length_pos_of_mem (List.mem_filter.2 ⟨xs x, v⟩))⟩)), Nat.lt_of_lt_of_le big (C.good.1.length_le_of_subset fun u x =>
        List.mem_filter.2 ⟨xs x, decide_eq_true (.inr (.inr (gv u x (ne u x))))⟩)⟩
theorem bari_step (go : D'.over = false) (z : ∀ u ∈ Z, ¬ waits D (D.partySlot u)) (hn : n ≤ 5) (bx : Bar X Z D n) (b : BarI X Z D i n) :
    BarI X Z D' i (n + 1) := by
  have m := C.wide.2.1 hi.1
  obtain ⟨w', g⟩ := e.wf F.sheet w ov
  obtain ⟨id, z1⟩ := gl_rest w C ov hz z
  have ii := tm_idle (hz.2 i hi.1).1 (z i hi.1)
  have ns : ¬ Stop s D := fun c => by rw [e.ends (.inl c)] at go; cases go
  refine (tm_wave F w t C ov hz hi no cl rs ns ii (n := n + 1) (by omega)
    (fun u hu => (bx u hu).elim (fun c => c) (told_reach F w t C ov hu (id u hu) (pg_pick F w t cl ns hu)))
    (b.elim (fun c => c) (tm_told w C ov hz hi no (by omega) ii)) z1).elim (fun r => .inl (r.mono w' w g m)) fun r => .inr ?_
  have tn := e.turn i m
  unfold Owed at r
  rw [if_pos (by omega)] at r
  generalize D'.partySlot i = h' at tn
  cases tn with
  | stay _ d => exact absurd r.1 (d go)
  | ring => exact r.2
  | ask _ d | give d => exact absurd d r.1.2.2.2.2.1
  | shut d => rw [go] at d; cases d
theorem bari_end (go : D'.over = true) (ns : ¬ Stop s D) (z : late = true → ∀ u ∈ Z, ¬ waits D (D.partySlot u))
    (b : 9 ≤ D.lates → late = true ∧ BarI X Z D i 6) : (D'.partySlot i).sent = true := by
  have m := C.wide.2.1 hi.1
  have q := w.partySlot i m
  have nm := hz.2 i hi.1
  have r : Reach X D i 7 := by
    rcases (e.why go).resolve_left ns with c | ⟨c, nd⟩
    · exact (b c).2.elim (fun c => c) (tm_told w C ov hz hi no (by omega) (tm_idle nm.1 (z (b c).1 i hi.1)))
    have y := c.elim z fun c u hu => c u (C.wide.2.1 hu)
    obtain ⟨id, z1⟩ := gl_rest w C ov hz y
    have up : ∀ n, n ≤ 6 → (∀ u ∈ X, Reach X D u (n + 1)) ∧ Reach X D i (n + 1) := fun n => by
      induction n with
      | zero => exact fun _ => ⟨fun u hu => z1 u (hz.1 hu), z1 i hi.1⟩
      | succ n ih =>
        intro hn
        have k : ∀ u ∈ Z, ¬ Owed s X Z D u (n + 1) := fun u hu r => by
          unfold Owed at r
          rw [if_pos hn] at r
          exact (nd u (C.wide.2.1 hu)).1 r.1
        obtain ⟨a, d⟩ := ih (by omega)
        exact ⟨fun u hu => (wave F w t C cl ns ov id (by omega) a (fun _ => z1) hu).resolve_right (k u (hz.1 hu)),
          (tm_wave F w t C ov hz hi no cl rs ns (tm_idle nm.1 (y i hi.1)) (by omega) a d z1).resolve_right (k i hi.1)⟩
    exact (up 6 (by omega)).2
  have kd : keyed D (D.partySlot i) := (tm_level (j := 3) F w C hz hi rs ns (by omega) r).resolve_right fun c => by
    obtain ⟨a, b⟩ := q.deep 2 c
    obtain ⟨-, ⟨-, y | y⟩, -⟩ := q.keys 2 a
    · have := F.sheet.n.2.1; omega
    · rw [b] at y; exact y.1 rfl
  have tn := e.turn i m
  generalize D'.partySlot i = h' at tn
  cases tn with
  | stay d => exact (pg_ended q ov nm.2 nm.1 ((d go).resolve_right (by rw [nm.1]; nofun))).1
  | ring d | ask d => exact absurd (go.symm.trans d) nofun
  | give => rfl
  | shut _ d => exact absurd kd d
end Threshold.Moulin.Out.F
