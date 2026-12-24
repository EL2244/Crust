import MoulinMajority.Adaptive.Proof.LightCommitRest
/-! # The light simulator: the cases of a reply, a start, and a new session -/
noncomputable section
namespace MoulinMajority.Adaptive.Light
open Classical Finset Function Shared.Games Moulin.Proof Common
open MoulinMajority.LightSimulator (leaves_then leaves_any leaves_mono)
variable {G : Setup} {α β : Type} {w : World G} {n : Notes G} {owed : Owed G} {a b : PrepRun G} {I : SessionId G} {c : ℕ} {r : Broadcast G} {p : Private G}

theorem differ_fill (V) : (fill owed V w).KeysDiffer (fillRun owed V a) = w.KeysDiffer a := by
  have e (a : PrepRun G) (i) : (fillRun owed V a).own.1.named i ≠ none ↔ a.own.1.named i ≠ none := by simp [fillRun]
  funext j
  have u : (fill owed V w).peerRun a.transcript j = (w.peerRun a.transcript j).map (fillRun owed V) := List.find?_map ..
  refine propext (or_congr (e a j) ?_)
  rw [show (fillRun owed V a).transcript = a.transcript from rfl, show (fillRun owed V a).party = a.party from rfl, u]
  cases w.peerRun a.transcript j with
  | none => simp
  | some b => simpa using e b a.party
variable [Bad]
def Wrong (w : World G) (c : ℕ) (r : Broadcast G) (a : PrepRun G) : Prop :=
  a.transcript.past.length = 0 ∧ ¬ (r.nonces a.party = .inl c ∧ ∀ j i, r.nonces j = .inl i → i < w.runs.length)
abbrev took (w : World G) (r : Broadcast G) (p : Private G) (a : PrepRun G) :=
  a.take w.tags (fun j => a.transcript.past.length = 2 ∧ w.KeysDiffer a j) r p
theorem took_fill (V) : took (fill owed V w) r p (fillRun owed V a) = took w r p a := by
  unfold took; rw [differ_fill]; rfl
omit [Bad] in
theorem wrong_fill (V) : Wrong (fill owed V w) c r (fillRun owed V a) ↔ Wrong w c r a := by
  unfold Wrong; rw [show (fill owed V w).runs.length = w.runs.length from List.length_map ..]; rfl
variable (μ : Mode G (M G))
theorem reply_none (e : w.runs[c]? = none) : Adaptive.answer Task.plan μ (.reply c r p) w = pure (.quiet, w) := by simp only [Adaptive.answer, e]
theorem reply_idle (e : w.runs[c]? = some a) (e' : took w r p a = none) : Adaptive.answer Task.plan μ (.reply c r p) w = pure (.quiet, w) := by
  simp only [Adaptive.answer, e, e']
theorem reply_wrong {y} (e : w.runs[c]? = some a) (e' : took w r p a = some y) (q : Wrong w c r a) :
    Adaptive.answer Task.plan μ (.reply c r p) w = pure (.quiet, { w with runs := w.runs.set c { a with wait := none } }) := by
  unfold Wrong at q; simp only [Adaptive.answer, e, e', if_pos q]; rfl
theorem reply_ends {y} (e : w.runs[c]? = some a) (e' : took w r p a = some (.inl y)) (q : ¬ Wrong w c r a) :
    Adaptive.answer Task.plan μ (.reply c r p) w = pure (y, { w with runs := w.runs.set c { a with wait := none } }) := by
  unfold Wrong at q; simp only [Adaptive.answer, e, e', if_neg q]; rfl
theorem reply_goes {k} (e : w.runs[c]? = some a) (e' : took w r p a = some (.inr k)) (q : ¬ Wrong w c r a)
    (u : Transcript.sid ⟨a.transcript.task, r :: a.transcript.past⟩ = some I) :
    Adaptive.answer Task.plan μ (.reply c r p) w = if (w.tables.lookup I).isSome then rest μ c r p a k w
      else μ.table w >>= fun T => rest μ c r p a k { w with tables := (I, T) :: w.tables } := by
  unfold Wrong at q; simp only [Adaptive.answer, e, e', if_neg q, u]
  split
  · rfl
  · exact bind_map_left ..
theorem settle_congr {μ' : Mode G (M G)} (h₁ : μ.firstCommit = μ'.firstCommit) (h₂ : μ.enter = μ'.enter) (x : PrepRun G) (k) :
    w.settle μ c x k = w.settle μ' c x k := by
  cases k <;> simp only [World.settle, World.commit, h₁, h₂]
omit [Bad] μ in
theorem mode_parts (F s : Finset (Party G)) : (modeFor F s).firstCommit = (Sim.modeAt F F).firstCommit ∧ (modeFor F s).enter = (Sim.modeAt F F).enter ∧
    (modeFor F s).dither = (Sim.modeAt F F).dither ∧ (modeFor F s).takes = (Sim.modeAt F F).takes ∧ (modeFor F s).online = (Sim.modeAt F F).online := by
  unfold modeFor
  dsimp only
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩
theorem settle_mode (F s : Finset (Party G)) (x : PrepRun G) (k) : w.settle (modeFor F s) c x k = w.settle (Sim.modeAt F F) c x k :=
  settle_congr _ (mode_parts F s).1 (mode_parts F s).2.1 x k
theorem rest_mode (F s : Finset (Party G)) (k) : rest (modeFor F s) c r p a k w = rest (Sim.modeAt F F) c r p a k w := by
  unfold rest
  simp only [settle_mode, (mode_parts F s).2.2.1]

omit [Bad] μ
theorem keys_cons (T : Table G) : keys { w with tables := (I, T) :: w.tables } = keys w ++ [I] := by simp [keys]
theorem Sane.table (i : Sane w n owed) (I : SessionId G) (ω : Coins G) :
    Sane { w with tables := (I, ω.T) :: w.tables } { n with coins := n.coins ++ [ω] } owed := by
  refine ⟨fun c a e => ?_, by simp [i.count], i.passed, fun no J y u v => ?_, i.noted⟩ <;> rw [keys_cons]
  · have g := i.runs c a e
    exact ⟨g.ok, g.seat, g.flow, fun J h => ⟨(g.named J h).1, List.mem_append_left _ (g.named J h).2⟩⟩
  · obtain ⟨x, y⟩ := i.moved no J y u v
    exact ⟨(List.getElem?_append_left (List.getElem?_eq_some_iff.1 x).1).trans x, y⟩
theorem fillRun_update {K} (g : Good K c a) (h : I ∉ K) (U : Ghost G) (u : Coins G) :
    fillRun owed (Ghost.tables (update U I u)) a = fillRun owed U.tables a := by
  unfold fillRun
  cases e : a.transcript.sid with
  | none => rfl
  | some J =>
    have : J ≠ I := fun x => h (x ▸ (g.named J e).2)
    simp only [Option.elim, Ghost.tables, update_of_ne this]
theorem fill_new (i : Sane w n owed) (h : I ∉ keys w) (U : Ghost G) (ω u : Coins G) :
    fill owed (Ghost.tables (update U I u)) { w with tables := (I, ω.T) :: w.tables } =
      { fill owed U.tables w with tables := (I, (merge (seats I.1) ω u).T) :: (fill owed U.tables w).tables } := by
  have e₁ : w.runs.map (fillRun owed (Ghost.tables (update U I u))) = w.runs.map (fillRun owed U.tables) :=
    List.map_congr_left fun a m => let ⟨c, e⟩ := List.mem_iff_getElem?.1 m; fillRun_update (i.runs c a e) h U u
  simp only [fill, e₁, List.map_cons, Ghost.tables, update_self, merge]
  congr 2
  refine List.map_congr_left fun y m => ?_
  have : y.1 ≠ I := fun x => h (x ▸ List.mem_map_of_mem (List.mem_reverse.2 m))
  simp only [update_of_ne this]
theorem notes_new (i : Sane w n owed) (h : I ∉ keys w) (U : Ghost G) (ω u : Coins G) :
    fillNotes { w with tables := (I, ω.T) :: w.tables } (update U I u) { n with coins := n.coins ++ [ω] } =
      { fillNotes w U n with coins := (fillNotes w U n).coins ++ [merge (seats I.1) ω u] } := by
  have l : n.coins.length = (keys w).length := by rw [keys, List.length_map, List.length_reverse, i.count]
  simp only [fillNotes, keys_cons, fillCoins, List.mapIdx_append, List.mapIdx_cons, List.mapIdx_nil, zero_add, l,
    List.getElem?_concat_length, Option.elim, update_self]
  congr 2
  refine List.ext_getElem? fun k => ?_
  rw [List.getElem?_mapIdx, List.getElem?_mapIdx]
  cases e : n.coins[k]? with
  | none => rfl
  | some x =>
    have q : k < (keys w).length := l ▸ (List.getElem?_eq_some_iff.1 e).1
    have : (keys w)[k] ≠ I := fun z => h (z ▸ List.getElem_mem q)
    simp only [List.getElem?_append_left q, List.getElem?_eq_getElem q, Option.map_some, update_of_ne this]
theorem Sane.start (i : Sane w n owed) (g : Good (keys w) w.runs.length a) : Sane { w with runs := w.runs ++ [a] } n owed := by
  refine ⟨fun k x u => ?_, i.count, i.passed, i.moved, fun y m => let ⟨b, hb, q⟩ := i.noted y m; ⟨b, List.mem_append_left _ hb, q⟩⟩
  rcases lt_or_ge k w.runs.length with q | q
  · exact i.runs k x ((List.getElem?_append_left q).symm.trans u)
  · have v := (List.getElem?_append_right q).symm.trans u
    obtain ⟨p, rfl⟩ := List.getElem?_eq_some_iff.1 v
    obtain rfl : k = w.runs.length := by simp only [List.length_singleton] at p; omega
    simpa using (show Good (keys { w with runs := w.runs ++ [a] }) w.runs.length a from g)
theorem begin_tracks [Bad] (hG : G.Fit) (i : Sane w n owed) (F S : Finset (Party G)) (j : Party G) (t : Task G) (s : State G) :
    Tracks owed (keys w) (fun U => begin (Sim.modeAt F F) j t (fill owed U.tables w) s (fillNotes w U n)) (begin (modeFor F S) j t w s n) := by
  let a : PrepRun G := ⟨j, ⟨t, []⟩, (⟨fun _ => none, 0, ∅⟩, 0), [], none, none⟩
  have e (μ : Mode G (M G)) (u : μ.takes = (Sim.modeAt F F).takes) (w : World G) (n : Notes G) : begin μ j t w s n =
      (if t.Ok ∧ j ∈ (t.parties ∪ t.receivers) \ G.corrupt ∧ w.runs.length < G.maxRuns ∧ (s.share t j).isSome = true then
        World.settle { w with runs := w.runs ++ [a] } μ w.runs.length a (t.plan.party t j) else pure (.quiet, w) : M G _) s n := by
    unfold begin; rw [u]; rfl
  have len (V) : (fill owed V w).runs.length = w.runs.length := List.length_map ..
  by_cases q : t.Ok ∧ j ∈ (t.parties ∪ t.receivers) \ G.corrupt ∧ w.runs.length < G.maxRuns ∧ (s.share t j).isSome = true
  · have g : Good (keys w) w.runs.length a := ⟨q.1, (mem_sdiff.1 q.2.1).1, nofun, nofun⟩
    refine (settle_tracks (F := F) hG (i.start g) g (fun x u J v => ?_) (local_member (i := j) hG q.1) s).of_eq (fun U => ?_) ?_
    · obtain rfl : a = x := Option.some.inj (List.getElem?_concat_length.symm.trans u)
      cases v
    · rw [e _ rfl, len, if_pos q]
      exact congrArg (fun l => World.settle { fill owed U.tables w with runs := l } (Sim.modeAt F F) w.runs.length a (t.plan.party t j) s (fillNotes w U n))
        (List.map_append (l₂ := [a])).symm
    · rw [e _ (mode_parts F S).2.2.2.1, if_pos q, settle_mode]
  · refine (Tracks.pure i Response.quiet s).of_eq (fun U => ?_) ?_
    · rw [e _ rfl, len, if_neg q]; rfl
    · rw [e _ (mode_parts F S).2.2.2.1, if_neg q]; rfl
end MoulinMajority.Adaptive.Light
