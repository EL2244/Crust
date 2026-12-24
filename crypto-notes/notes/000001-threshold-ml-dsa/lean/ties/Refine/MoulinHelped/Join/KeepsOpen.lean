import Refine.MoulinHelped.Join.KeepsEasy
import Refine.MoulinHelped.Join.KeepsStop
import Refine.MoulinHelped.Join.StartTask
open MoulinHelped
/-! # A start that both sides take, and one that both refuse -/
noncomputable section
namespace Refine.Helped
open Rust hiding le
open Classical Finset Shared.Games Moulin.Proof Common Aeneas.Std moulin_majority
variable {G : Setup} {k : Kit G} {X : Tables} {Ready : moulin_helped.deposit.Ready → Here G → OutputShares → ReadyBatch → Prop}
  {Signs : Phases G} {M n : ℕ} {w : World G} {t : Count × List (Seen G)}
  {s : OnState G} {ch : Pick} {u : Fin 2 → Fin 64 → Fin 256}
variable {j : Party G} {task : Bytes}

/-- The count of the first seed of a start. -/
def firstCall (task : Bytes) : ℕ := if Keying task then 0 else 2
/-- The world with the start counted. -/
abbrev World.counted (w : World G) (j : Party G) (task : Bytes) : World G := { w with count := w.count.after j task }
theorem relay_start (T : Tied k X Ready Signs n w t s) (ad : w.count.Admits k j task) (f : Feed) : relayAt k X ch (.start j task) t s f =
    let g := wireAt k X ch (.start j task) s.1.1 (s.1.2.2, (hedged s (firstCall task)).2) f
    ((g.1, w.count.after j task, if g.1.isSome then t.2 ++ [{ party := j, task := task, online := false, root := t.2.length }] else t.2), joined g.2.1, g.2.2) := by
  obtain ⟨a, b⟩ := t
  obtain rfl : a = w.count := T.count
  unfold relayAt; simp only [relayed, if_pos ad]; rfl
/-- The start of a session waits after its first message, or refuses. -/
theorem start_waits {β : Type} (d : Duty G) (rest : Last (PrepResult G) → Run G β) (t₀ : MoulinHelped.Task G) (parts) (l : Line) :
    (∃ m f l', opening X (startRun X.K d rest) j t₀ parts l = .wait m f l') ∨ ∃ l', opening X (startRun X.K d rest) j t₀ parts l = .done (.error .refused) l' := by
  unfold opening startRun
  let H := Here.begin j t₀ parts
  by_cases hk : ∀ i ∈ (H.l.fields.filter (H.l.party ∈ ·.senders H.l.task)).flatMap (·.targets H.l.task H.l.party), X.K.key (d.hostKey i)
  · left
    rw [Ev.run_bind, show next X ((setup X.K d).run (Here.begin j t₀ parts)).run l = _ from (setup_ends X X.K d H l hk).2]
    dsimp only
    rw [Ev.get_bind, member_send, early_send]
    dsimp only
    rw [if_neg]
    · exact ⟨_, _, _, rfl⟩
    · unfold Here.IsLast
      show ¬ (t₀.rounds.getD 0 []).any _ = true
      rcases t₀ with ρ | ⟨S, key, K, _ | k, u, T⟩ | ⟨S, key, ρ⟩ <;> simp [Task.rounds]
  · right
    push_neg at hk
    exact ⟨_, (endsR_bind_err (setup_fail X X.K d H l hk)).2⟩
theorem Count.le_after (c : Count) (j : Party G) (task) : c.keying ≤ (c.after j task).keying ∧ c.led ≤ (c.after j task).led :=
  ⟨Nat.le_add_right .., Nat.le_add_right ..⟩
/-- A state of the game that has one more run or none, and the same links and records. -/
theorem Tied.recount (T : Tied k X Ready Signs n w t s) {s' : OnState G} (W : Well k X s') (F : Framed none s s') (e1 : s'.1.1 = s.1.1)
    (e2 : s'.1.2.2.2 = s.1.2.2.2) (e3 : s'.1.2.2.1.committed = s.1.2.2.1.committed) (runs : s'.1.2.2.1.runs.length ≤ n + 1)
    (led : s'.1.2.2.1.runs.countP (fun a => a.transcript.task.IsLeader a.party ∧ a.transcript.task.cap.1 = 0) ≤ (w.count.after j task).led)
    (rings : s'.2.2.2.length ≤ 256 * (w.count.after j task).keying) :
    Tied k X Ready Signs (n + 1) (w.counted j task) (w.count.after j task, t.2) s' := by
  have g : Grown Ready Signs t.2 none w s (w.counted j task) s' := .of_framed F T.well.names rfl (fun _ h => h) rfl (by rw [e1]) (by rw [e2]) (by rw [e3]) rfl
    (by rw [e2]) rfl
  exact T.next g W T.whole rfl (e1 ▸ T.committees) T.once (fun _ h => .inl h) (e1 ▸ T.links) T.seen (fun c e r a b => .inl ⟨nofun, a, b⟩)
    T.distinct (by rw [e1, e2]; exact T.lengths) (fun x h => .inl (by unfold rows at h ⊢; rwa [e1, e2] at h))
    (e2 ▸ T.started.imp fun _ _ h => h.grow g) (fun τ h => .inl (e2 ▸ h)) (fun _ h => h) (by rewrite [e2]; exact fun _ h => h) (fun _ h => .inl h)
    runs led rings (e2 ▸ T.met.trans (by omega)) (T.extra.same rfl rfl fun _ h => .inl (e2 ▸ h))
/-- A start that the game refuses leaves its state. -/
theorem Tied.refused (T : Tied k X Ready Signs n w t s) (ad : w.count.Admits k j task)
    (h : ∀ parts t₀ keys, testsOf X s.1.1 j task = some (parts, t₀, keys) → ¬ (t₀.Ok ∧ j ∈ t₀.parties ∪ t₀.receivers)) (f : Feed) :
    (relayAt k X ch (.start j task) t s f).1.1 = none ∧ Tied k X Ready Signs (n + 1) (w.counted j task)
      (relayAt k X ch (.start j task) t s f).1.2 (relayAt k X ch (.start j task) t s f).2.1 := by
  rw [relay_start T ad, wire_start_refused k X ch _ _ _ h]
  have T' := T.hedged (firstCall task)
  have c := w.count.le_after j task
  exact ⟨rfl, T'.recount T'.well (.refl' _ _) rfl rfl rfl (T.runs.trans (Nat.le_succ _)) (T.led.trans c.2) (T.rings.trans (by omega))⟩
theorem Tied.committeeKey (T : Tied k X Ready Signs n w t s) {i : Party G} {y c} (h : (G.committee i, y, c) ∈ w.committees) : Helped.committeeKey s.1.1 i = keyIn y i := by
  have : s.1.1.committees.lookup (G.committee i) = some (y, List.ofFn (X.hashOf "cohort" [y])) := by
    rw [T.committees]
    have nd := T.once
    revert h nd
    generalize w.committees = l
    induction l with
    | nil => exact nofun
    | cons a l ih =>
      intro h nd
      rw [List.map_cons, List.nodup_cons] at nd
      rcases List.mem_cons.1 h with rfl | h
      · simp
      · have : G.committee i ≠ a.1 := fun e => nd.1 (e ▸ List.mem_map.2 ⟨_, h, rfl⟩)
        rw [List.map_cons, List.lookup_cons, beq_false_of_ne this]; exact ih h nd.2
  rw [Helped.committeeKey, this]; rfl

/-- What a start that both sides take reads of the task t₀. -/
structure Opening (k : Kit G) (X : Tables) (w : World G) (s : OnState G) (j : Party G) (task : Bytes) (parts : List Bytes) (t₀ : MoulinHelped.Task G)
    (keys : Party G → ℕ) (d : Duty G) : Prop where
  (tests : testsOf X s.1.1 j task = some (parts, t₀, keys)) (ok : t₀.Ok) (mem : j ∈ t₀.parties ∪ t₀.receivers)
  (keying : Keying task ↔ t₀.attempts = 0) (leads : Leads j task ↔ t₀.IsLeader j ∧ t₀.cap.1 = 0)
  homes : t₀.attempts = 0 → ∀ i, i ∈ t₀.parties ∨ i ∈ t₀.receivers → ∃ y c, (G.committee i, y, c) ∈ w.committees ∧ d.hostKey i = keyIn y i
  keys : ∀ i ∈ t₀.partyList ++ t₀.receiverList, i ≠ j → j ∈ t₀.parties → i ∈ t₀.parties → (∀ ρ, t₀ ≠ .keygen ρ) →
    s.2.1.pairs.getD (keys i) [] = d.keys i ∧ keys i < s.2.1.pairs.length
theorem Env.sizes (E : Env k X Ready Signs M) {t₀ : MoulinHelped.Task G} (ok : t₀.Ok) :
    #t₀.parties ≤ 128 ∧ #t₀.receivers ≤ 128 ∧ (j ∈ t₀.parties → j ∉ t₀.receivers) ∧ t₀.candidates ≤ 64 := by
  have on (ρ) : #(G.members ρ) ≤ 128 := (G.members ρ).eq_empty_or_nonempty.elim (fun e => by simp [e]) fun h => (E.c32 h).2.2.2
  refine ⟨(card_le_card ok.1).trans (on _), ?_, fun a b => ?_, ?_⟩
  · cases t₀ <;> first | exact on _ | simp [Task.receivers]
  · rcases t₀ with _ | _ | ⟨S, key, ρ⟩
    exacts [by simp [Task.receivers] at b, by simp [Task.receivers] at b, ok.2.2.2.1 ((mem_filter.1 b).2.symm.trans (mem_filter.1 (ok.1 a)).2)]
  · have : t₀.attempts ≤ 32 := by
      rcases t₀ with _ | ⟨S, key, K, a, b, c⟩ | _
      exacts [Nat.zero_le _, ok.2.2.2.2.1, Nat.zero_le _]
    unfold Task.candidates Task.audits; split <;> omega
/-- The caps of the game leave room for a start of party j on this task. -/
def Free (X : Tables) (s : OnState G) (j : Party G) (task : Bytes) : Prop := s.1.2.2.1.runs.length < G.maxRuns ∧ ∀ parts t₀ keys,
  testsOf X s.1.1 j task = some (parts, t₀, keys) → t₀.IsLeader j → t₀.cap.1 ≠ 0 →
    s.1.2.2.1.runs.countP (fun a => a.transcript.task.IsLeader a.party ∧ a.transcript.task.cap.1 = t₀.cap.1) < t₀.cap.2
theorem Tied.free (E : Env k X Ready Signs M) (T : Tied k X Ready Signs n w t s) (hn : n < M) : Free X s j task := by
  obtain ⟨r1, r2, r3, -⟩ := E.reach
  have runs := T.runs
  refine ⟨by omega, fun _ t₀ _ _ _ c => ?_⟩
  have := List.countP_le_length (p := fun a : PrepRun G => a.transcript.task.IsLeader a.party ∧ a.transcript.task.cap.1 = t₀.cap.1) (l := s.1.2.2.1.runs)
  rcases t₀ with _ | _ | _
  · exact absurd rfl c
  all_goals show _ < _; simp only [Task.cap] at this ⊢; omega
/-- A start that both sides take shows the same message and keeps the tie. -/
theorem Tied.opens (E : Env k X Ready Signs M) (T : Tied k X Ready Signs n w t s) (hn : Free X s j task) (ad : w.count.Admits k j task)
    {parts t₀ keys d} (O : Opening k X w s j task parts t₀ keys d) {δ σ : Type} {ready : δ → Option (OutputShares × ReadyBatch × Bytes)} {share rest}
    (hS : Seam X.K ready t₀ share rest) (hs : s.1.2.2.2.share t₀ j = some share) {At : σ → Stage G (Last δ) → Prop}
    {r : Result (core.result.Result (σ × alloc.vec.Vec U8) Abort)}
    (hr : WP.spec r (Starts At (opening X (startRun X.K d rest) j t₀ parts (lineOf k w j (firstCall task) u))))
    {base : Option (Owned G)} {f : σ → Stands} (making : ∀ x, (f x).Making) (nr : ∀ l : Link G, l.task = t₀ → l.parts = parts → ∀ st, TaskTie w s ⟨j, task, base, st, none⟩ l)
    (st : ∀ w' s' c x g r, Grown Ready Signs t.2 none w s w' s' → At x (.waits g) → r.online = false →
      Tracks X w' s' ready c ⟨j, task, base, f x, none⟩ r (.waits g) → StandTie k X w' s' Ready Signs c ⟨j, task, base, f x, none⟩ r) :
    let z := (w.counted j task).after r fun
      | .Ok (x, m) => (some (bytes m.val), { w.counted j task with sessions := w.sessions ++ [⟨j, task, base, f x, none⟩] })
      | .Err a => (heard a, w.counted j task)
    let y := relayAt k X ch (.start j task) t s ⟨List.ofFn u, 0⟩
    z.1 = y.1.1 ∧ Tied k X Ready Signs (n + 1) z.2 y.1.2 y.2.1 := by
  intro z y
  obtain ⟨v, hv, ev⟩ := (w.counted j task).after_spec hr fun
      | .Ok (x, m) => (some (bytes m.val), { w.counted j task with sessions := w.sessions ++ [⟨j, task, base, f x, none⟩] })
      | .Err a => (heard a, w.counted j task)
  have T' := T.hedged (firstCall task)
  obtain ⟨z1, z2, z3, z4⟩ := E.sizes (j := j) O.ok
  obtain ⟨g1, g2, g3⟩ := targets_sizes z1 z2 z3
  have runs := T.runs
  have core : t₀.Ok ∧ j ∈ (t₀.parties ∪ t₀.receivers) \ G.corrupt ∧ s.1.2.2.1.runs.length < G.maxRuns ∧ (s.1.2.2.2.share t₀ j).isSome ∧
      (t₀.IsLeader j → s.1.2.2.1.runs.countP (fun a => a.transcript.task.IsLeader a.party ∧ a.transcript.task.cap.1 = t₀.cap.1) < t₀.cap.2) := by
    refine ⟨O.ok, mem_sdiff.2 ⟨O.mem, ad.1⟩, hn.1, by rw [hs]; rfl, fun a => ?_⟩
    have := hn.2 _ _ _ O.tests a
    rcases t₀ with _ | _ | _
    exacts [T.led.trans_lt (ad.2.2.2 (O.leads.2 ⟨a, rfl⟩)), this nofun, this nofun]
  have tz (i) (hi : i ∈ openTargets t₀ j) : t₀.attempts = 0 := by_contra fun c => by rw [g3 c] at hi; cases hi
  have OA : OpensAt k (Helped.hedged s (firstCall task)) j t₀ keys d := by
    refine ⟨core, fun i hi => ?_, fun i hi hC => ?_, ?_, by omega, O.keys⟩
    · obtain ⟨y, c, m, e⟩ := O.homes (tz i hi) i (g2 i hi)
      exact e.trans (T.committeeKey m).symm
    · obtain ⟨y, c, m, -⟩ := O.homes (tz i hi) i (g2 i hi)
      refine ⟨(T.committeeKey m).trans (((T.formed _ m).2 i (mem_filter.2 ⟨mem_univ _, rfl⟩) hC).trans ?_), E.ok.2.2.1 i⟩
      rw [← T.seeds]; exact (congrFun T.well.safePk _).symm
    · by_cases c : t₀.attempts = 0
      · have := ad.2.2.1 (O.keying.2 c); have := T.rings; have := List.length_filter_le (fun i => decide (i ∉ G.corrupt)) (openTargets t₀ j)
        exact .inr (show s.2.2.2.length + _ ≤ _ by omega)
      · exact .inl (g3 c)
  have A := start_joined k X ch (s := Helped.hedged s (firstCall task)) O.tests OA (E.kem ▸ hS) hs (lineOf k w j (firstCall task) u).host ⟨List.ofFn u, 0⟩
    ⟨(congrFun T.seeds _).symm, rfl, fun _ _ => rfl⟩ E.ok.1 (by simp)
  obtain ⟨⟨b1, b2, b3, b4⟩, B⟩ := start_state (k := k) (ch := ch) (b := (s.1.2.2, (Helped.hedged s (firstCall task)).2)) (f := ⟨List.ofFn u, 0⟩) O.tests core
  have W := T'.well.move (ch := ch) (.start j task) nofun ⟨List.ofFn u, 0⟩ _ rfl
  rw [show z = _ from ev, show y = _ from relay_start T ad _]
  rw [← E.kem] at A
  change Agree k (shown ready) _ _ _ _ (opening X (startRun X.K d rest) j t₀ parts (lineOf k w j (firstCall task) u)) at A
  dsimp only [Helped.hedged] at A b1 b2 b3 b4 B W ⊢
  generalize wireAt k X ch (.start j task) s.1.1 _ _ = g at *
  have c := w.count.le_after j task
  have led : (joined g.2.1).1.2.2.1.runs.countP (fun a => a.transcript.task.IsLeader a.party ∧ a.transcript.task.cap.1 = 0) ≤ (w.count.after j task).led := by
    show g.2.1.2.1.1.runs.countP _ ≤ w.count.led + _
    rw [b1, List.countP_append]
    refine Nat.add_le_add T.led ?_
    split_ifs with a
    · exact List.countP_le_length
    · simpa [firstRun, ← O.leads] using mt O.leads.2 a
  have rings : (joined g.2.1).2.2.2.length ≤ 256 * (w.count.after j task).keying := by
    have := T.rings
    show g.2.1.2.2.2.2.length ≤ 256 * (w.count.keying + _)
    split_ifs with a
    · omega
    · rw [g3 (mt O.keying.2 a)] at b4; exact b4.trans this
  have runs' : (joined g.2.1).1.2.2.1.runs.length ≤ n + 1 := by show g.2.1.2.1.1.runs.length ≤ _; rw [b1]; simpa using runs
  have e2 : (joined g.2.1).1.2.2.2 = s.1.2.2.2 := congrArg (·.2) b1
  have e3 : (joined g.2.1).1.2.2.1.committed = s.1.2.2.1.committed := congrArg (·.1.committed) b1
  rcases start_waits (X := X) (j := j) d rest t₀ parts (lineOf k w j (firstCall task) u) with ⟨m, q, l', e⟩ | ⟨l', e⟩ <;> rw [show opening _ _ _ _ _ _ = _ from e] at hv A
  · obtain ⟨x, v, rfl, ev, hx⟩ := hv
    obtain ⟨a1, p, rfl, J, -⟩ := A
    obtain ⟨-, l, el, l1, l2, l3, l4, l5, l6⟩ := B.resolve_left fun c => by simp [a1] at c
    obtain ⟨W, F, -⟩ := W (congrArg (·.barred) el) (congrArg (·.pk) el) b2
    have F : Framed none s (joined g.2.1) := ⟨F.links, F.length, F.kems, F.pairs, F.names, F.seeds, F.wire⟩
    have er : (joined g.2.1).1.1.stored = s.1.1.stored := congrArg (·.stored) el
    have ls : (joined g.2.1).1.1.links = s.1.1.links ++ [l] := congrArg (·.links) el
    have gr : Grown Ready Signs t.2 none w s { w.counted j task with sessions := w.sessions ++ [⟨j, task, base, f x, none⟩] } (joined g.2.1) :=
      ⟨F, T.well.names, rfl, fun _ h => h, by unfold rows; rewrite [er, e2]; exact fun _ h => h, by rw [e3], ⟨[], by rw [e2]; rfl, nofun, Nat.zero_le _⟩,
        fun b e bt _ a d => ⟨e, prefix_at (List.prefix_append _ _) a, bt, d, id, fun _ _ p h => ⟨p, h, rfl, rfl, rfl⟩⟩,
        fun e h i a => ⟨e, List.mem_append_left _ h, rfl, a⟩, fun e h mk i a => (by
          rcases List.mem_append.1 h with h | h
          · exact .inl ⟨e, h, rfl, a, mk⟩
          · cases List.mem_singleton.1 h; cases a),
        fun _ _ _ _ _ _ _ _ _ _ _ _ _ => by rw [e2]; exact ⟨rfl, rfl⟩, fun _ h => .inl h⟩
    have old {α : Type} {L : List α} {a b : α} {c : ℕ} (h : (L ++ [a])[c]? = some b) : L[c]? = some b ∨ c = L.length ∧ b = a := by
      by_cases u : c < L.length
      · exact .inl (List.getElem?_append_left u ▸ h)
      · rw [List.getElem?_append_right (by omega), List.getElem?_singleton] at h
        split_ifs at h; cases h; exact .inr ⟨by omega, rfl⟩
    simp only [a1, Option.isSome_some, if_true, ev]
    refine ⟨trivial, T.next gr W T.whole rfl ((congrArg (·.committees) el).trans T.committees) T.once (fun _ h => .inl h)
      (by rw [ls]; simp [T.links]) (by simp [T.seen]) (fun c e r he hr => ?_) (fun c c' e e' h h' mk pa i ne => ?_) (by rw [er, e2]; exact T.lengths)
      (fun x h => .inl (by unfold rows at h ⊢; rwa [er, e2] at h)) (e2 ▸ T.started.imp fun _ _ h => h.grow gr) (fun τ h => .inl (e2 ▸ h))
      (fun _ h => h) (by rewrite [e2]; exact fun _ h => h) (fun _ h => .inl h) runs' led rings (e2 ▸ T.met.trans (by omega))
      (T.extra.start T.seen rfl rfl ?_ rfl (fun b e => by have := making x; dsimp only at e; rw [e] at this; exact this) (by rw [e2]))⟩
    · rcases old he with he | ⟨rfl, rfl⟩ <;> rcases old hr with hr | ⟨hc, rfl⟩
      · exact .inl ⟨nofun, he, hr⟩
      · exact absurd (List.getElem?_eq_some_iff.1 he).1 (by rw [hc, T.seen]; exact lt_irrefl _)
      · exact absurd (List.getElem?_eq_some_iff.1 hr).1 (by rw [T.seen]; exact lt_irrefl _)
      have hl : (joined g.2.1).1.1.links[w.sessions.length]? = some l := by rw [ls, ← T.links]; simp
      refine .inr ⟨rfl, rfl, rfl, ad.1, st _ _ _ x _ _ gr hx rfl ⟨rfl, p, l, rfl, T.links ▸ J, fun l' i a h v => ?_, hl,
        ⟨l1, (nr l l2 l3 _).grow gr, fun _ => rfl, fun h => by omega, by simp [l5], fun _ => .inl l4, fun h => absurd l5 h, l1 ▸ l2 ▸ O.mem⟩,
        fun l' i a h _ v => ?_⟩⟩
      all_goals cases hl.symm.trans h; rw [v] at l6; cases l6
    · rcases old h with h | ⟨-, rfl⟩
      · rcases old h' with h' | ⟨-, rfl⟩
        exacts [T.distinct c c' e e' h h' mk pa i ne, absurd i.symm ne]
      · exact absurd rfl ne
    · have := making x
      unfold Placed
      dsimp only
      generalize f x = g at this
      cases g <;> first | exact ⟨rfl, T.seen⟩ | exact this.elim
  · obtain ⟨a, rfl, rfl⟩ := hv
    have a1 : g.1 = none := A.1
    obtain ⟨-, el⟩ := B.resolve_right fun c => c.1 a1
    obtain ⟨W, F, -⟩ := W (congrArg (·.barred) el) (congrArg (·.pk) el) b2
    simp only [a1, Option.isSome_none, Bool.false_eq_true, if_false]
    exact ⟨rfl, T.recount W ⟨F.links, F.length, F.kems, F.pairs, F.names, F.seeds, F.wire⟩ el e2 e3 runs' led rings⟩
end Refine.Helped
