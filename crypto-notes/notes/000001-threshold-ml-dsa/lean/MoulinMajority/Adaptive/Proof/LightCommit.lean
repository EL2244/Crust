import MoulinMajority.Adaptive.Proof.LightCommitBase
/-! # The light simulator: commits and messages before the commit point -/
noncomputable section
namespace MoulinMajority.Adaptive.Light
open Classical Finset Function Shared.Games Moulin.Proof Common
open MoulinMajority.LightSimulator (leaves_then leaves_any leaves_mono)
open Moulin.Engine (nth)
variable {G : Setup} {α β : Type} {w : World G} {n : Notes G} {owed : Owed G} {a b : PrepRun G} {κ : PrepResult G} {I : SessionId G} {c : ℕ}

abbrev M (G : Setup) := StateT (State G) (Sims G)
section
variable [Bad] {μ : Mode G (M G)}
def tail (μ : Mode G (M G)) (a : PrepRun G) (κ : PrepResult G) (I : SessionId G) (w : World G) : M G (Response G × World G) :=
  let no := (w.committed.map (·.1)).idxOf I; let o := w.own a
  (·, w) <$> μ.enter ⟨a.party, a.transcript.afterCommit, no, (w.committed.take no).countP (·.1.1 matches .keygen _), κ.revealed,
    κ.out a.party o + Pi.single .pad (padOver a.party a.transcript.task.parties o.streams .online) + (w.committed.lookup I).getD 0 a.party⟩
theorem pass_some (e : a.transcript.sid = some I) : World.commit w μ a κ = if (w.committed.lookup I).isSome then tail μ a κ I w
    else μ.firstCommit w a κ >>= fun v => tail μ a κ I { w with committed := w.committed ++ [(I, v)] } := by
  unfold World.commit
  rw [e]
  dsimp only [Option.elim]
  split_ifs
  · rfl
  · exact bind_map_left ..
end
theorem run_pair (p : M G α) (f : α → β) (s : State G) (n : Notes G) :
    (f <$> p) s n = (fun r => ((f r.1.1, r.1.2), r.2)) <$> p s n := by
  show ((f <$> p).run s).run n = _ <$> (p.run s).run n
  rw [StateT.run_map, StateT.run_map]
theorem lookup_mem {A B : Type} [BEq A] [LawfulBEq A] {l : List (A × B)} {x : A} (h : (l.lookup x).isSome) : x ∈ l.map (·.1) := by
  obtain ⟨y, e⟩ := Option.isSome_iff_exists.1 h
  obtain ⟨l₁, l₂, rfl, -⟩ := List.lookup_eq_some_iff.1 e
  simp
/-- What the simulator adds at an entry. -/
def more (F : Finset (Party G)) (n : Notes G) (no : ℕ) (t : Task G) (j : Party G) : OutputShares :=
  (n.moved[no]?.bind fun y => n.coins[y.k]?.map fun ω => @Moved.added G (Bad.of F) y ω t j).getD 0
theorem enter_eq (F : Finset (Party G)) (e : Entry G) (s : State G) (n : Notes G) : (Sim.modeAt F F).enter e s n =
    @State.enter (Bad.of F) G _ _ (Sim.hooksAt F) { e with out := e.out + more F n e.runNo e.transcript.task e.party } s n := rfl
theorem more_eq (F : Finset (Party G)) (i : Sane w n owed) (m : I ∈ w.committed.map (·.1)) {j} (seat : j ∈ seats I.1) (U : Ghost G) (t : Task G) :
    more F (fillNotes w U n) ((w.committed.map (·.1)).idxOf I) t j = more F n ((w.committed.map (·.1)).idxOf I) t j := by
  have l := List.idxOf_lt_length_of_mem m
  have u := List.getElem_idxOf l
  rw [List.getElem_map] at u
  generalize (w.committed.map (·.1)).idxOf I = no at l u
  unfold more
  rw [show (fillNotes w U n).moved = n.moved from rfl]
  cases hy : n.moved[no]? with
  | none => rfl
  | some y =>
    obtain ⟨p, q⟩ := i.moved no _ y (List.getElem?_eq_getElem (by simpa using l)) hy
    rw [u] at p q
    have x (ω u t) := @added_eq G (Bad.of F) (seats I.1) y j (q ▸ subset_union_left) seat ω u t
    simp only [Option.bind_some, fillNotes, fillCoins_get _ _ _ _ p, Option.map_map, comp_def, x]
variable [Bad] {F : Finset (Party G)}
def entryOf (a : PrepRun G) (κ : PrepResult G) (I : SessionId G) (w : World G) : Entry G :=
  let no := (w.committed.map (·.1)).idxOf I; let o := w.own a
  ⟨a.party, a.transcript.afterCommit, no, (w.committed.take no).countP (·.1.1 matches .keygen _), κ.revealed,
    κ.out a.party o + Pi.single .pad (padOver a.party a.transcript.task.parties o.streams .online) + (w.committed.lookup I).getD 0 a.party⟩
theorem tail_run (μ : Mode G (M G)) (s : State G) : tail μ a κ I w s n =
    (fun r => (((r.1.1, w), r.1.2), r.2)) <$> μ.enter (entryOf a κ I w) s n := run_pair ..
theorem entryOf_fill (V) (m : a.party ∈ seats a.transcript.task) (o : Outs a.transcript.task κ) :
    entryOf (fillRun owed V a) κ I (fill owed V w) = entryOf a κ I w := by
  have near := own_near owed V w m
  unfold entryOf
  dsimp only
  rw [show (fillRun owed V a).party = a.party from rfl, show (fillRun owed V a).transcript = a.transcript from rfl,
    o _ _ _ near, pad_eq fun j hj => near.keys j (mem_union_left _ hj)]
  rfl
theorem tail_tracks (i : Sane w n owed) (g : Good (keys w) c a) (e : a.transcript.sid = some I) (m : I ∈ w.committed.map (·.1))
    (o : Outs a.transcript.task κ) (s : State G) : Tracks owed (keys w)
      (fun U => tail (Sim.modeAt F F) (fillRun owed U.tables a) κ I (fill owed U.tables w) s (fillNotes w U n))
      (tail (Sim.modeAt F F) a κ I w s n) := by
  let E := entryOf a κ I w
  refine ((@framed_enter G F (Bad.of F) { E with out := E.out + more F n E.runNo E.transcript.task E.party } s).tracks i id).of_eq (fun U => ?_) ?_
  · rw [tail_run, entryOf_fill _ g.seat o, enter_eq, show more F (fillNotes w U n) E.runNo E.transcript.task E.party = _ from
      more_eq F i m (rid_task e ▸ g.seat) U _]
    rfl
  · rw [tail_run, enter_eq]; rfl
omit [Bad] in
theorem Sane.commit (i : Sane w n owed) {k : ℕ} {y : Moved G} (e : (keys w)[k]? = some I) (u : y.k = k ∧ y.crew = I.1.parties) (v) :
    Sane { w with committed := w.committed ++ [(I, v)] } { n with moved := n.moved ++ [y] } owed := by
  refine ⟨i.runs, i.count, by simp [i.passed], fun no J x p q => ?_, i.noted⟩
  rcases lt_or_ge no w.committed.length with l | l
  · exact i.moved no J x ((List.getElem?_append_left l).symm.trans p) ((List.getElem?_append_left (i.passed ▸ l)).symm.trans q)
  · have p' := (List.getElem?_append_right l).symm.trans p
    have q' := (List.getElem?_append_right (i.passed ▸ l : n.moved.length ≤ no)).symm.trans q
    obtain rfl : J = (I, v) := List.mem_singleton.1 (List.mem_of_getElem? p')
    obtain rfl : x = y := List.mem_singleton.1 (List.mem_of_getElem? q')
    exact ⟨u.1 ▸ e, u.2⟩
theorem commit_tracks (hG : G.Fit) (i : Sane w n owed) (g : Good (keys w) c a) (o : Outs a.transcript.task κ) (s : State G) :
    Tracks owed (keys w) (fun U => World.commit (fill owed U.tables w) (Sim.modeAt F F) (fillRun owed U.tables a) κ s (fillNotes w U n))
      (World.commit w (Sim.modeAt F F) a κ s n) := by
  cases e : a.transcript.sid with
  | none =>
    refine (Tracks.pure i Response.quiet s).of_eq (fun U => ?_) ?_
    · unfold World.commit; rw [show (fillRun owed U.tables a).transcript.sid = none from e]; rfl
    · unfold World.commit; rw [e]; rfl
  | some I =>
    have e' (U : Ghost G) : (fillRun owed U.tables a).transcript.sid = some I := e
    by_cases q : (w.committed.lookup I).isSome
    · refine (tail_tracks (F := F) i g e (lookup_mem q) o s).of_eq (fun U => ?_) ?_
      · rw [pass_some (e' U), if_pos (by exact q)]
      · rw [pass_some e, if_pos q]
    obtain ⟨k, x, y⟩ := index_of e (g.named I e).2
    obtain ⟨ω, z⟩ := i.coin y
    let W : World G := { w with committed := w.committed ++ [(I, 0)] }
    have first (w : World G) (a : PrepRun G) (n : Notes G) (ω) (x : w.index a.transcript = some k) (z : n.coins[k]? = some ω)
        (f : (Party G → OutputShares) → M G (Response G × World G)) : ((Sim.modeAt F F).firstCommit w a κ >>= f) s n =
          @Sim.opening G (Bad.of F) (w.frozen F F) a κ k ω >>= fun v => f 0 s { n with moved := n.moved ++ [v] } := by
      show (Option.elim ((w.index a.transcript).bind fun k => n.coins[k]?.map (k, ·)) _ _ : OverIdeal _) >>= _ = _
      rw [x, Option.bind_some, z]
      exact bind_map_left ..
    have lv := @opening_leaves G (Bad.of F) (w.frozen F F) a κ k ω
    have go (v : Moved G) (u : v.k = k ∧ v.crew = a.transcript.task.parties) := tail_tracks (F := F) (w := W) (c := c)
      (i.commit y ⟨u.1, u.2.trans (by rw [rid_task e])⟩ 0) g e (by simp [W]) o s
    rw [pass_some e, if_neg q, first w a n ω x z]
    refine ⟨fun U => ?_, leaves_then (fun v u => (go v u).2) lv⟩
    have z' : (fillNotes w U n).coins[k]? = some (merge (seats a.transcript.task) ω (U I)) := by
      rw [fillNotes, fillCoins_get _ _ _ _ y, z, rid_task e]; rfl
    dsimp only
    rw [pass_some (e' U), if_neg (by exact q), first _ (fillRun owed U.tables a) _ _ ((index_fill ..).trans x) z', @opening_eq G w n owed (Bad.of F) hG i F F _ a κ g.ok o,
      _root_.map_bind]
    exact bind_leaves (fun v u => (go v u).1 U) lv
end MoulinMajority.Adaptive.Light
