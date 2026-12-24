import MoulinHelped.Adaptive.Proof.BriefPlan
/-! # Entries that wait in the buffer, and their release -/
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
open MoulinMajority
namespace MoulinHelped.Adaptive.Queue
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (X)
open Moulin.Proof.Up (fixed_bind)
open MoulinHelped.Adaptive.Gap
open scoped ENNReal
variable {G : Setup} {g : Oracles} {w w' : World G} {s : State G} {ds : List (Due G)} {q : Entries G} {C : Crowd G} {a : PrepRun G}
  {κ : PrepResult G} {I : SessionId G} {v x : Party G → OutputShares} {tk : Task G → Party G → Bool} {e e' : Entry G} {h h' : Held G} {i : ℕ}

theorem Waits.goes (H : Waits w ds q e e') (h : w.Goes tk w') : Waits w' ds q e e' := by
  obtain ⟨no, j, d, D, y, y', h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := H
  have : w'.of no = w.of no := by unfold World.of; rw [h.passed]
  exact ⟨no, j, d, D, y, y', h1, h.passed ▸ h2, h3, this ▸ h4, this ▸ h5, h6, h7, h8, h.entered _ _ h9⟩
theorem Waits.first (H : Waits w ds q e e') (D' : Due G) : Waits (w.with I v) (ds ++ [D']) (q ++ [(I, x)]) e e' := by
  obtain ⟨no, j, d, D, y, y', h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := H
  have : (w.with I v).of no = w.of no := of_with (List.getElem?_eq_some_iff.1 h2).1.le
  exact ⟨no, j, d, D, y, y', (List.getElem?_append_left (List.getElem?_eq_some_iff.1 h1).1).trans h1,
    (List.getElem?_append_left (List.getElem?_eq_some_iff.1 h2).1).trans h2,
    (List.getElem?_append_left (List.getElem?_eq_some_iff.1 h3).1).trans h3, this ▸ h4, this ▸ h5, h6, h7, h8, h9⟩
/-- The entry of a run that passes waits on both sides. -/
theorem waits_entry (hG : G.Ok) (W : Well w g s ds) (rids : q.map (·.1) = w.committed.map (·.1))
    (run : a ∈ w.runs ∧ a.result = some κ ∧ a.transcript.sid = some I) :
    Waits w ds q (w.entryAt I a κ).trim (World.entryAt { w with committed := q } I a κ).trim := by
  obtain ⟨no, D, v, hD, hv, he, len, up, seat, -⟩ := enters_holds G w ds a κ I hG W.sane W.owes run.1 run.2.1 run.2.2
  have nd := W.sane.passed.1
  obtain ⟨⟨I', v'⟩, hv', rfl⟩ : ∃ y, q[no]? = some y ∧ y.1 = I := by
    have := congrArg (·[no]?) rids
    simpa [List.getElem?_map, hv] using this
  have raw : κ.out a.party (w.own a) + Pi.single .pad (padOver a.party (a.transcript.task.padSet a.party) (w.own a).streams .online) = D.raw a.party := by
    have := congrArg Entry.out he
    simp only [World.entryAt, lookup_of_get nd hv, Option.getD_some] at this
    exact add_right_cancel this
  have he' : World.entryAt { w with committed := q } I' a κ = ⟨a.party, a.transcript.afterCommit, no, w.of no, D.told, D.raw a.party + v' a.party⟩ := by
    have h1 := congrArg Entry.runNo he; have h2 := congrArg Entry.revealed he
    simp only [World.entryAt] at h1 h2 ⊢
    rw [rids, h1, h2, lookup_of_get (rids ▸ nd) hv', ← raw]
    exact congrArg (Entry.mk _ _ _ · _ _) (countP_fst _ (fun x y e => by rw [e]) (by rw [List.map_take, List.map_take, rids]))
  obtain ⟨-, -, -, pays⟩ := W.owes.get hD
  obtain ⟨len', up'⟩ := Transcript.after_step len up fun h => by have := pays.packed h; omega
  refine ⟨no, a.party, _, D, _, _, hD, hv, hv', congrArg _ he, congrArg _ he', by rw [← up']; rfl, ?_,
    by rwa [Transcript.after_t, Task.after_old, Task.after_new], ?_⟩
  · rw [← up', Transcript.upto, len', Nat.add_sub_cancel_left, List.drop_one]
  · obtain ⟨c, hc⟩ := List.getElem?_of_mem run.1
    have := ((W.sane.runs c a hc).mate (List.ne_nil_of_length_pos (by omega))).1
    exact ⟨a, by rw [mate_congr (d' := a.transcript) (by rw [← up, Transcript.rid_upto _ pays.long.1])]; exact this, by rw [run.2.1]; rfl⟩
/-- It differs from each entry that waited before. -/
theorem waits_new (hG : G.Ok) {ds' : List (Due G)} (W' : Well w' g s (ds ++ ds')) (H : Waits w ds q e e')
    (run : a ∈ w'.runs ∧ a.result = some κ ∧ a.transcript.sid = some I) (h : ¬ w.Entered a.transcript a.party) :
    e.party = (w'.entryAt I a κ).trim.party → e.runNo ≠ (w'.entryAt I a κ).trim.runNo := fun e1 e2 => by
  obtain ⟨no, D, v, hD, -, en, -, up, -⟩ := enters_holds G w' _ a κ I hG W'.sane W'.owes run.1 run.2.1 run.2.2
  obtain ⟨no', j, d, D', y, y', h1, -, -, rfl, -, -, -, -, h9⟩ := H
  rw [en] at e1 e2
  obtain rfl : no' = no := e2
  obtain rfl : j = a.party := e1
  have long := (Up.owes_get W'.owes hD).long.1
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 h1).1, h1] at hD
  obtain rfl := Option.some.inj hD
  unfold World.Entered at h9 h
  rw [mate_congr (d' := a.transcript) (by rw [← up, Transcript.rid_upto _ long])] at h9
  exact h h9

omit [Bad] in
theorem forall₂_get {α β : Type} {R : α → β → Prop} {x : List α} {y : List β} (h : List.Forall₂ R x y) (i : ℕ) :
    x[i]? = none ∧ y[i]? = none ∨ ∃ a b, x[i]? = some a ∧ y[i]? = some b ∧ R a b := by
  by_cases c : i < x.length
  · exact .inr ⟨_, _, List.getElem?_eq_getElem c, List.getElem?_eq_getElem (h.length_eq ▸ c), h.get c _⟩
  · exact .inl ⟨List.getElem?_eq_none (not_lt.1 c), List.getElem?_eq_none (h.length_eq ▸ not_lt.1 c)⟩
theorem Queued.start : Queued (G := G) .empty [] [] Held.init Held.init := ⟨.nil, rfl, .nil, nofun⟩
theorem Queued.goes (B : Queued w ds q h h') (go : w.Goes tk w') : Queued w' ds q h h' :=
  ⟨B.waits.imp fun _ _ H => H.goes go, B.used, B.apart, B.came⟩
theorem Queued.first {D} (B : Queued w ds q h h') : Queued (w.with I v) (ds ++ [D]) (q ++ [(I, x)]) h h' :=
  ⟨B.waits.imp fun _ _ H => H.first D, B.used, B.apart, B.came⟩
/-- A run passes, and its entry joins both buffers. The buffers were those of w, and w' follows. -/
theorem Queued.add (hG : G.Ok) {ds' : List (Due G)} {q' : Entries G} (B : Queued w ds q h h') (B' : Queued w' (ds ++ ds') q' h h')
    (W' : Well w' g s (ds ++ ds')) (rids : q'.map (·.1) = w'.committed.map (·.1))
    (run : a ∈ w'.runs ∧ a.result = some κ ∧ a.transcript.sid = some I) (fresh : ¬ w.Entered a.transcript a.party) :
    Queued w' (ds ++ ds') q' (queue h (w'.entryAt I a κ)) (queue h' (World.entryAt { w' with committed := q' } I a κ)) := by
  refine ⟨List.rel_append B'.waits (.cons (waits_entry hG W' rids run) .nil), B.used, List.pairwise_append.2 ⟨B.apart, List.pairwise_singleton ..,
    fun y hy _ m => ?_⟩, fun b hb => let ⟨i, hi, x, hx, r⟩ := B.came b hb
      ⟨i, hi, x, (List.getElem?_append_left (List.getElem?_eq_some_iff.1 hx).1).trans hx, r⟩⟩
  obtain ⟨i, hi⟩ := List.getElem?_of_mem hy
  rcases forall₂_get B.waits i with ⟨c, -⟩ | ⟨_, y', c, -, wt⟩ <;> cases hi.symm.trans c
  exact List.mem_singleton.1 m ▸ waits_new hG W' wt run fresh
/-- A move at the runs. -/
theorem Queued.plain (B : Queued w ds q h h') {s s' : State G} (m : Up.Among h.s s) : Queued w ds q { h with s := s } { h' with s := s' } :=
  ⟨B.waits, B.used, B.apart, fun b hb => let ⟨a, ha, e1, e2⟩ := m b hb; e1 ▸ e2 ▸ B.came a ha⟩
/-- Entry number i waits on both sides or on none, and its party has no run in its session. -/
theorem Queued.due (B : Queued w ds q h h') (i : ℕ) : due h i = none ∧ due h' i = none ∨ ∃ e e', due h i = some e ∧ due h' i = some e' ∧
    h.buf[i]? = some e ∧ Waits w ds q e e' ∧ ∀ b ∈ h.s.runs, b.party = e.party → b.own.1 ≠ e.runNo := by
  unfold Queue.due
  rw [B.used]
  split_ifs with hi
  · exact .inl ⟨rfl, rfl⟩
  refine (forall₂_get B.waits i).imp_right fun ⟨e, e', he, he', wt⟩ => ⟨e, e', he, he', he, wt, fun b hb e1 e2 => ?_⟩
  obtain ⟨i', hi', x, hx, e3, e4⟩ := B.came b hb
  have ne : i' ≠ i := fun c => hi (c ▸ hi')
  obtain ⟨l1, rfl⟩ := List.getElem?_eq_some_iff.1 hx
  obtain ⟨l2, rfl⟩ := List.getElem?_eq_some_iff.1 he
  rcases lt_or_gt_of_ne ne with c | c
  · exact List.pairwise_iff_getElem.1 B.apart _ _ l1 l2 c (e3.trans e1) (e4.trans e2)
  · exact List.pairwise_iff_getElem.1 B.apart _ _ l2 l1 c (e3.trans e1).symm (e4.trans e2).symm
theorem Queued.freed (B : Queued w ds q h h') (he : h.buf[i]? = some e) {s s' : State G}
    (came : ∀ b ∈ s.runs, (∃ a ∈ h.s.runs, a.party = b.party ∧ a.own.1 = b.own.1) ∨ b.party = e.party ∧ b.own.1 = e.runNo) :
    Queued w ds q (freed h i s) (freed h' i s') := by
  refine ⟨B.waits, congrArg (i :: ·) B.used, B.apart, fun b hb => ?_⟩
  rcases came b hb with ⟨a, ha, e1, e2⟩ | ⟨e1, e2⟩
  · obtain ⟨i', hi', r⟩ := B.came a ha
    exact ⟨i', List.mem_cons_of_mem _ hi', e1 ▸ e2 ▸ r⟩
  · exact ⟨i, List.mem_cons_self, e, he, e1.symm, e2.symm⟩

/-! ## The release -/
/-- The transcript with which a party enters the session of C. -/
def head (C : Crowd G) (r : Broadcast G) : Transcript G := ⟨C.t, r :: C.base.past⟩
omit [Bad] in
theorem head_under (r : Broadcast G) : C.Under (head C r) :=
  ⟨le_rfl, by simp only [head, Transcript.upto, Crowd.len, List.length_cons, Nat.add_sub_cancel, Nat.add_sub_cancel_left, List.drop_one, List.tail_cons]⟩
omit [Bad] in
theorem head_at (r : Broadcast G) : C.at (head C r) = 0 := Nat.sub_self _
theorem Waits.opened (h : Waits w ds q e e') (r : Broadcast G) : ∃ (C : Crowd G) (D : Due G) (v : Party G → OutputShares) (x' : SessionId G × (Party G → OutputShares)),
    (w.crowds ds)[C.no]? = some C ∧ ds[C.no]? = some D ∧ q[C.no]? = some x' ∧ C.base = D.base.afterCommit ∧ e.runNo = C.no ∧
    C.E e.party = fill C.t e.party (D.key e.party) (D.raw e.party + v e.party) ∧
    e.rehead r = Entry.trim ⟨e.party, head C r, C.no, C.of, C.told, D.raw e.party + v e.party⟩ ∧
    e'.rehead r = Entry.trim ⟨e.party, head C r, C.no, C.of, C.told, D.raw e.party + x'.2 e.party⟩ ∧
    e.party ∈ (C.t.parties ∪ C.t.receivers) \ G.corrupt ∧ w.Entered D.base e.party := by
  obtain ⟨no, j, ⟨t, past⟩, D, x, x', hD, hx, hx', rfl, rfl, ht, tail, seat, en⟩ := h
  dsimp only at ht tail seat
  subst ht
  refine ⟨crowdAt w no D, D, x.2, x', ?_, hD, hx', rfl, rfl, ?_, ?_, ?_, seat, en⟩
  · show (w.crowds ds)[no]? = _
    rw [crowds_at, hD]; rfl
  · simp only [crowdAt, hx]; rfl
  · rw [rehead_trim]; simp only [Entry.rehead, tail]; rfl
  · rw [rehead_trim]; simp only [Entry.rehead, tail]; rfl
theorem fill_share (W : Well w g s ds) {D : Due G} (hD : ds[C.no]? = some D) (hb : C.base = D.base.afterCommit) {j : Party G}
    (seat : j ∈ (C.t.parties ∪ C.t.receivers) \ G.corrupt) (o : OutputShares) : fill C.t j ((s.share C.t j).getD 0) o = fill C.t j (D.key j) o := by
  have key : ∀ j ∈ C.t.parties \ G.corrupt, s.share C.t j = some (D.key j) := by rw [Crowd.t, hb]; exact (W.keys _ D hD).1
  have hs := mem_sdiff.1 seat
  exact fill_congr hs.1 (fun h => by rw [key _ (mem_sdiff.2 ⟨h, hs.2⟩)]; rfl) _
/-- The state stays well at a release. -/
theorem release_well (W : Well w g s ds) (H : Waits w ds q e e') (fresh : ∀ b ∈ s.runs, b.party = e.party → b.own.1 ≠ e.runNo) (r : Broadcast G) :
    ∀ y ∈ (fixed g (State.enter mute (e.rehead r) s)).support, Well w g y.2 ds ∧
      ∀ b ∈ y.2.runs, (∃ a ∈ s.runs, a.party = b.party ∧ a.own.1 = b.own.1) ∨ b.party = e.party ∧ b.own.1 = e.runNo := by
  intro y hy
  obtain ⟨C, D, v, x', hC, hD, -, hb, no, E, he, -, seat, en⟩ := H.opened r
  rw [he, enter_trim] at hy
  have sub := recs_enter g _ _ s y hy
  rw [enter_eq, fixed_bind, PMF.mem_support_bind_iff] at hy
  obtain ⟨u, -, hy⟩ := hy
  rw [fixed_settle g _ _ _ (add_get ..), PMF.mem_support_pure_iff] at hy
  subst hy
  set e₀ : Entry G := ⟨e.party, head C r, C.no, C.of, C.told, D.raw e.party + v e.party⟩
  have T := (W.tidy.enter (e := e₀) hC (head_under r) (head_at r) seat rfl rfl ((fill_share W hD hb seat _).trans E.symm)
    (fun b hb e1 e2 => fresh b hb e1 (e2.trans no.symm)) u).2
  have n : ¬ C.Short (e₀.run s u).transcript := fun h => by
    have : 3 ≤ C.at (head C r) := h.1.2
    rw [head_at] at this; omega
  have S := (W.shorts.add (s' := s.add (e₀.run s u)) (a := e₀.run s u) hC n rfl rfl).ends (add_get ..) hC n e₀.flow
  have among := Up.among_ends (g := g) (add_get s (e₀.run s u)) e₀.flow
  generalize State.ends g _ _ _ _ = y at T S sub among ⊢
  have came (b) (hb : b ∈ y.2.runs) : (∃ a ∈ s.runs, a.party = b.party ∧ a.own.1 = b.own.1) ∨ b.party = e.party ∧ b.own.1 = e.runNo := by
    obtain ⟨x, hx, e1, e2⟩ := among b hb
    rcases List.mem_append.1 hx with hx | hx
    · exact .inl ⟨x, hx, e1, e2⟩
    · obtain rfl := List.mem_singleton.1 hx
      exact .inr ⟨e1.symm, e2.symm.trans no.symm⟩
  refine ⟨W.late T S sub fun b hb D' hD' => ?_, came⟩
  rcases came b hb with ⟨x, hx, e1, e2⟩ | ⟨e1, e2⟩
  · exact e1 ▸ W.entered x hx D' (e2 ▸ hD')
  · obtain rfl : D = D' := Option.some.inj (hD.symm.trans (no ▸ e2 ▸ hD'))
    exact e1 ▸ en
/-- The relation between the two games stays at a release. -/
theorem release_tied {γ b b'} (W : Well w g s ds) (T : Tied g w s ds q γ b b') (H : Waits w ds q e e')
    (fresh : ∀ b ∈ s.runs, b.party = e.party → b.own.1 ≠ e.runNo) (r : Broadcast G) (F F' : Response G × State G → ℝ≥0∞)
    (h : ∀ y s' γ', (y, s') ∈ (fixed g (State.enter mute (e.rehead r) s)).support → Tied g w s' ds q γ' b b' → F (y, s') ≤ F' (y, less s' γ')) :
    avg (fixed g (State.enter mute (e.rehead r) s)) F ≤ avg (fixed g (State.enter mute (e'.rehead r) (less s γ))) F' := by
  obtain ⟨C, D, v, x', hC, hD, hx', hb, no, E, he, he', seat, -⟩ := H.opened r
  rw [no] at fresh
  generalize e.party = j at *
  rw [he, enter_trim] at h ⊢
  rw [he', enter_trim]
  set e₀ : Entry G := ⟨j, head C r, C.no, C.of, C.told, D.raw j + v j⟩
  set e₁ : Entry G := ⟨j, head C r, C.no, C.of, C.told, D.raw j + x'.2 j⟩
  rw [enter_eq, fixed_bind] at h
  rw [enter_eq, enter_eq, fixed_bind, fixed_bind]
  have run (u) : (less s γ).add (e₁.run (less s γ) u) = less (s.add (e₀.run s u)) γ := by
    have := T.due C.no D C _ hD hC hx' j seat fresh
    simp only [State.add, less, List.map_append, List.map_singleton, Entry.run, lower]
    congr 6
    show fill C.t j ((s.share C.t j).getD 0) e₁.out + _ = fill C.t j ((s.share C.t j).getD 0) e₀.out + _ - γ C.no j
    rw [fill_share W hD hb seat, fill_share W hD hb seat, add_sub_right_comm, this, E]
  have fl : e₀.flow = C.flow g j (head C r) := entry_flow W.tidy hC (head_under r) (head_at r) rfl rfl rfl
  rw [show e₁.draw mute = e₀.draw mute from rfl, Up.mean_bind, Up.mean_bind]
  refine Up.mean_mono _ fun u hu => ?_
  obtain ⟨γ', e1, T'⟩ := settle_tied (a := e₀.run s u) (T.grow (grows_add rfl)) hC (add_get s (e₀.run s u)) rfl (head_under r) seat nofun
    fun _ h2 => absurd ((head_at r).symm.trans h2) (by decide)
  have e2 := fixed_settle g (fun _ => drawWideMask) (pad := fixedPad none) e₀.flow _ (add_get s (e₀.run s u))
  rw [show e₁.flow = e₀.flow from rfl, run, less_size, e2, fixed_settle g _ _ _ (less_at (add_get s (e₀.run s u))), fl, Up.mean_pure,
    Up.mean_pure]
  refine (h _ _ _ ?_ T').trans_eq (congrArg F' e1.symm)
  exact (PMF.mem_support_bind_iff ..).2 ⟨u, hu, by rw [e2, fl]; exact (PMF.mem_support_pure_iff ..).2 rfl⟩
end MoulinHelped.Adaptive.Queue
