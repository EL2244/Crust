import MoulinHelped.Adaptive.Witness.InBatchOnline
import MoulinHelped.Adaptive.Static.Proof.FlowMove
/-! # After an early fall: the steps before the commit point

All runs that wait lie in the session I with the table T. After the fall of j the other runs hold their streams with j as names. -/
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.Witness.Early
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
open MoulinHelped.Correct (Tables)
variable {G : Setup} {g : Tables} {j : Party G} {I : SessionId G} {T : Table G} {W w w' : World G} {f : ℕ → ℕ}
  {B : List (Party G × KeyInfo × Vals)} {s s' : State G}

def renamed (a : PrepRun G) (nm : Party G → Option (PairStreams × PairStreams)) : PrepRun G := { a with own := ({ a.own.1 with named := nm }, a.own.2) }
def kept (j : Party G) (T : Table G) (i : Party G) : Party G → Option (PairStreams × PairStreams) := update (fun _ => none) j (some (T i j, T j i))
def pass (I : SessionId G) (P : List (SessionId G × (Party G → OutputShares))) := if (P.lookup I).isSome then P else P ++ [(I, 0)]
theorem pass_pass (P) : pass I (pass I P) = pass I P := by
  unfold pass
  split_ifs with h h'
  · rfl
  · rfl
  · exact absurd (by simp [List.lookup_append]) h'
theorem pass_some (P) : ((pass I P).lookup I).isSome := by
  unfold pass
  split_ifs with h
  · exact h
  · simp [List.lookup_append]
structure Near (j : Party G) (I : SessionId G) (T : Table G) (W w w' : World G) : Prop where
  heads : heads w' = heads W
  runs : ∀ (c : ℕ) a, w.runs[c]? = some a → a.party ≠ j → ∃ nm, w'.runs[c]? = some (renamed a nm) ∧ (a.wait.isSome → nm = kept j T a.party)
  still : ∀ (c : ℕ) a, W.runs[c]? = some a → a.party = j → w'.runs[c]? = some a
  live : ∀ a ∈ w.runs, a.wait.isSome → a.transcript.sid = some I ∧ a.own.1.named = fun _ => none
  clean : ∀ b ∈ w'.runs, b.party ≠ j → b.transcript.sid = some I → ∀ i ≠ j, b.own.1.named i = none
  table : w.tables.lookup I = some T ∧ w'.tables.lookup I = some T
  tags : ∀ e ∈ w.tags, e.1 ≠ j → e ∈ w'.tags
  committed : pass I w'.committed = pass I w.committed
  done : ∀ a ∈ w.runs, a.party ≠ j → a.transcript.sid = some I → a.result.isSome → (w'.committed.lookup I).isSome
theorem Near.setMine (h : Near j I T W w w') {c} {b : PrepRun G} (hb : b.party = j)
    (lv : b.wait.isSome → b.transcript.sid = some I ∧ b.own.1.named = fun _ => none) {l : List (Tag G)} (hl : ∀ e ∈ l, e.1 = j) :
    Near j I T W { w with runs := w.runs.set c b, tags := l ++ w.tags } w' :=
  ⟨h.heads, fun i a e n => (of_set e).elim (fun u => absurd (u.2 ▸ hb) n) fun u => h.runs i a u.2 n, h.still,
    fun a m => (List.mem_or_eq_of_mem_set m).elim (h.live a) fun e => e ▸ lv, h.clean, h.table,
    fun e m n => (List.mem_append.1 m).elim (fun u => absurd (hl e u) n) fun u => h.tags e u n, h.committed,
    fun a m => (List.mem_or_eq_of_mem_set m).elim (h.done a) fun e n => absurd (e ▸ hb) n⟩
theorem Near.set (h : Near j I T W w w') {c} {a b : PrepRun G} (ha : w.runs[c]? = some a) (n : a.party ≠ j) (e : b.party = a.party)
    (e' : b.transcript.task = a.transcript.task) (lv : b.wait.isSome → b.transcript.sid = some I ∧ b.own.1.named = fun _ => none)
    (hr : b.transcript.sid = some I → b.result.isSome → (w'.committed.lookup I).isSome) (l : List (Tag G)) :
    Near j I T W { w with runs := w.runs.set c b, tags := l ++ w.tags }
      { w' with runs := w'.runs.set c (renamed b (kept j T b.party)), tags := l ++ w'.tags } := by
  obtain ⟨nm, ha', -⟩ := h.runs c a ha n
  refine ⟨Eq.trans ?_ h.heads, fun i x u m => ?_, fun i x u m => ?_, fun x m => (List.mem_or_eq_of_mem_set m).elim (h.live x) fun e => e ▸ lv,
    fun x m => (List.mem_or_eq_of_mem_set m).elim (h.clean x) fun q _ _ i ne => by rw [q]; exact update_of_ne (f := fun _ => none) ne _, h.table,
    fun e m n => List.mem_append.2 ((List.mem_append.1 m).imp_right fun u => h.tags e u n), h.committed,
    fun x m => (List.mem_or_eq_of_mem_set m).elim (h.done x) fun q _ => q ▸ hr⟩
  · rw [← heads_set ha']; exact (List.map_set ..).trans (congrArg (List.set _ c) (Prod.ext e e'))
  · obtain ⟨rfl, rfl⟩ | ⟨ne, u⟩ := of_set u
    · exact ⟨_, List.getElem?_set_self (List.getElem?_eq_some_iff.1 ha').1, fun _ => rfl⟩
    · rw [List.getElem?_set_ne ne.symm]; exact h.runs i x u m
  · have := h.still i x u m
    rwa [List.getElem?_set_ne]
    rintro rfl
    exact n ((congrArg (·.party) (Option.some.inj (ha'.symm.trans this))).trans m)
theorem own_kept {a : PrepRun G} (hs : a.transcript.sid = some I) (hn : a.own.1.named = fun _ => none) (t : w.tables.lookup I = some T)
    (t' : w'.tables.lookup I = some T) : @World.own (Bad.of {j}) G w' (renamed a (kept j T a.party)) = @World.own (Bad.of (G := G) ∅) G w a := by
  simp only [World.own, renamed, hs, hn, Option.bind_some, t, t', Option.getD_some, corrupt_at, notMem_empty, if_false, Option.getD_none, mem_singleton]
  congr 1; funext i
  by_cases u : i = j
  · subst u; simp [kept]
  · simp [kept, u]
def entryOf (I : SessionId G) (P : List (SessionId G × (Party G → OutputShares))) (i : Party G) (d : Transcript G) (o : PartyState G) (κ : PrepResult G) : Entry G :=
  let no := (P.map (·.1)).idxOf I
  ⟨i, d.afterCommit, no, (P.take no).countP (·.1.1 matches .keygen _), κ.revealed,
    κ.out i o + Pi.single .pad (padOver i (d.task.padSet i) o.streams .online) + (P.lookup I).getD 0 i⟩
theorem commit_run [Bad] {a : PrepRun G} (hs : a.transcript.sid = some I) (κ) (s : State G) : World.commit w real a κ s =
    (fun r => ((r.1, { w with committed := pass I w.committed }), r.2)) <$>
      State.enter realHooks (entryOf I (pass I w.committed) a.party a.transcript (w.own a) κ) s := by
  simp only [World.commit, hs, Option.elim_some, pass]
  split_ifs <;> rfl
theorem settle_mineW [Bad] (h : Near j I T W w w') (k : At j B f s s') {c} {b : PrepRun G} (hb : b.party = j) (hs : b.transcript.sid = some I)
    (hn : b.own.1.named = fun _ => none) (hw : b.wait = none) (p : PreCommit G (PrepResult G)) {y}
    (m : y ∈ (fixed g (World.settle w real c b p s)).support) : Near j I T W y.1.2 w' ∧ At j B f y.2 s' ∧ y.1.2.runs.length = w.runs.length := by
  cases p with
  | ask x _ => exact x.elim
  | fail => obtain rfl := (PMF.mem_support_pure_iff _ _).1 m; exact ⟨h.setMine (l := []) hb (fun _ => ⟨hs, hn⟩) nofun, k, List.length_set⟩
  | send o q =>
    obtain rfl := (PMF.mem_support_pure_iff _ _).1 m
    refine ⟨?_, k, List.length_set⟩
    simp only [Run.send]
    split_ifs
    exacts [h.setMine (b := { b with wait := some q, log := (o, _) :: b.log }) (l := [(b.party, _, _)]) (by exact hb) (fun _ => ⟨hs, hn⟩) fun _ u => by rw [List.mem_singleton.1 u]; exact hb,
      h.setMine (b := { b with wait := some q, log := (o, _) :: b.log }) (l := []) (by exact hb) (fun _ => ⟨hs, hn⟩) nofun]
  | done κ =>
    rw [settle_done, commit_run (by exact hs), Up.fixed_map, PMF.mem_support_map_iff] at m
    obtain ⟨r, m, rfl⟩ := m
    have := h.setMine (c := c) (b := { b with result := some κ }) (l := []) hb (fun _ => ⟨hs, hn⟩) nofun
    exact ⟨⟨this.heads, this.runs, this.still, this.live, this.clean, this.table, this.tags, this.committed.trans (pass_pass _).symm, this.done⟩,
      enter_mine k (by exact hb) m, List.length_set⟩
theorem settle_otherW (h : Near j I T W w w') (k : At j B f s s') {c} {a b : PrepRun G} (ha : w.runs[c]? = some a) (n : a.party ≠ j) (e : b.party = a.party)
    (e' : b.transcript.task = a.transcript.task) (hs : b.transcript.sid = some I) (hn : b.own.1.named = fun _ => none)
    (hr : b.result.isSome → (w'.committed.lookup I).isSome) (p : PreCommit G (PrepResult G)) {y}
    (m : y ∈ (fixed g (@World.settle (Bad.of (G := G) ∅) G _ _ w (@real G (Bad.of (G := G) ∅)) c b p s)).support) :
    ∃ f' y', y' ∈ (fixed g (@World.settle (Bad.of {j}) G _ _ w' (@real G (Bad.of {j})) c (renamed b (kept j T b.party)) p s')).support ∧
      Near j I T W y.1.2 y'.1.2 ∧ At j B f' y.2 y'.2 ∧ y.1.2.runs.length = w.runs.length := by
  have o := own_kept (j := j) hs hn h.table.1 h.table.2
  cases p with
  | ask x _ => exact x.elim
  | fail =>
    obtain rfl := (PMF.mem_support_pure_iff _ _).1 m
    exact ⟨f, _, (PMF.mem_support_pure_iff _ _).2 rfl, h.set ha n e e' (fun _ => ⟨hs, hn⟩) (fun _ => hr) [], k, List.length_set⟩
  | send u q =>
    rw [@settle_fly (Bad.of (G := G) ∅)] at m
    rw [@settle_fly (Bad.of {j})]
    obtain rfl := (PMF.mem_support_pure_iff _ _).1 m
    refine ⟨f, _, (PMF.mem_support_pure_iff _ _).2 rfl, ?_, k, List.length_set⟩
    simp only [World.flown, o, show (renamed b (kept j T b.party)).party = b.party from rfl]
    split_ifs
    exacts [h.set (b := { b with wait := some q, log := (u, _) :: b.log }) ha n e e' (fun _ => ⟨hs, hn⟩) (fun _ => hr) [_],
      h.set (b := { b with wait := some q, log := (u, _) :: b.log }) ha n e e' (fun _ => ⟨hs, hn⟩) (fun _ => hr) []]
  | done κ =>
    rw [@settle_done (Bad.of (G := G) ∅), @commit_run G I _ (Bad.of (G := G) ∅) _ (by exact hs), Up.fixed_map, PMF.mem_support_map_iff] at m
    obtain ⟨r, m, rfl⟩ := m
    obtain ⟨f', s₂', m', k'⟩ := enter_other k (by exact e ▸ n) m
    have h₂ : Near j I T W { w with committed := pass I w.committed } { w' with committed := pass I w'.committed } :=
      ⟨h.heads, h.runs, h.still, h.live, h.clean, h.table, h.tags, congrArg (pass I) h.committed, fun _ _ _ _ _ => pass_some _⟩
    have := h₂.set (b := { b with result := some κ }) ha n e e' (fun _ => ⟨hs, hn⟩) (fun _ _ => pass_some _) []
    refine ⟨f', ((r.1, { w' with runs := w'.runs.set c _, committed := pass I w'.committed }), s₂'), ?_,
      this, k', List.length_set⟩
    rw [@settle_done (Bad.of {j}), @commit_run G I _ (Bad.of {j}) _ (by exact hs), Up.fixed_map, PMF.mem_support_map_iff]
    refine ⟨(r.1, s₂'), ?_, rfl⟩
    have q : entryOf I (pass I w'.committed) b.party b.transcript (@World.own (Bad.of {j}) G w' (renamed b (kept j T b.party))) κ =
      entryOf I (pass I w.committed) b.party b.transcript (@World.own (Bad.of (G := G) ∅) G w b) κ := by rw [o, h.committed]
    exact q ▸ m'
theorem take_inr [Bad] {a : PrepRun G} {tags ap r p k} : a.take tags ap r p = some (.inr k) ↔ ∃ q o b l, a.wait = some q ∧ a.log.head? = some (o, b) ∧
    l = (if o.spread then p.received false else r.list) ∧ ¬ (o.lists ∧ l a.party ≠ b.entry a.party) ∧ k = q r l ∧ ∀ i ∈ o.echo.erase a.party,
      ¬ (i ∈ p.spoiled ∨ i ∉ G.corrupt ∧ (ap i ∨ ∀ τ ∈ tags, ¬ (τ.1 = i ∧ τ.2.1 = a.transcript ∧ τ.2.2 a.party = l i))) := by
  unfold Run.take
  rcases hw : a.wait with _ | q
  · simp
  rcases hl : a.log.head? with _ | ⟨o, b⟩
  · simp
  simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq, Prod.mk.injEq]
  generalize hL : (if o.spread then p.received false else r.list) = l
  generalize hS : (o.echo.erase a.party).filter (fun i => i ∈ p.spoiled ∨ i ∉ G.corrupt ∧ (ap i ∨ ∀ τ ∈ tags, ¬ (τ.1 = i ∧ τ.2.1 = a.transcript ∧ τ.2.2 a.party = l i))) = S
  constructor
  · intro e
    by_cases u : o.lists ∧ l a.party ≠ b.entry a.party
    · rw [if_pos u] at e; cases e
    rw [if_neg u] at e
    rcases hm : S.min with _ | i <;> rw [hm] at e
    · exact ⟨q, o, b, l, rfl, ⟨rfl, rfl⟩, hL.symm, u, (Sum.inr.inj e).symm, filter_eq_empty_iff.1 (hS.trans (min_eq_top.1 hm))⟩
    · cases e
  · rintro ⟨_, _, _, _, rfl, ⟨rfl, rfl⟩, rfl, u, rfl, v⟩
    subst hL
    rw [if_neg u, ← hS, filter_eq_empty_iff.2 v]; rfl
theorem take_pass {a : PrepRun G} {nm tags tags' ap ap' r k} {p p' : Private G} (p₁ : p'.spoiled = p.spoiled) (p₂ : p'.received = p.received) (h : ∀ e ∈ tags, e.1 ≠ j → e ∈ tags') (hp : ∀ i ≠ j, ¬ ap' i)
    (e : @Run.take (Bad.of (G := G) ∅) G _ _ _ _ _ a tags ap r p = some (.inr k)) :
    @Run.take (Bad.of {j}) G _ _ _ _ _ (renamed a nm) tags' ap' r p' = some (.inr k) := by
  obtain ⟨q, o, b, l, e₁, e₂, e₃, e₄, e₅, e₆⟩ := (@take_inr G (Bad.of (G := G) ∅) ..).1 e
  refine (@take_inr G (Bad.of {j}) ..).2 ⟨q, o, b, l, e₁, e₂, p₂ ▸ e₃, e₄, e₅, fun i mi v => e₆ i mi (v.imp (p₁ ▸ ·) fun v => ⟨by simp [corrupt_at], .inr fun τ m x => ?_⟩)⟩
  have ne : i ≠ j := by simpa [corrupt_at] using v.1
  exact (v.2.resolve_left (hp i ne)) τ (h τ m (x.1 ▸ ne)) x
theorem sid_cons {d : Transcript G} (h : d.sid = some I) (r) : (⟨d.task, r :: d.past⟩ : Transcript G).sid = some I ∧ d.past.length ≠ 0 := by
  obtain ⟨t, _ | ⟨x, l⟩⟩ := d
  · cases h
  · exact ⟨h, nofun⟩
theorem hears_wait [Bad] {c r p y} {a : PrepRun G} (ha : w.runs[c]? = some a) (h : w.hears c r p = some y) : a.wait.isSome := by
  rcases hw : a.wait with _ | q
  · simp [World.hears, ha, Run.take, hw] at h
  · rfl
theorem hears_take [Bad] {c r p} {a : PrepRun G} (ha : w.runs[c]? = some a) (n : a.transcript.past.length ≠ 0) :
    w.hears c r p = a.take w.tags (fun i => a.transcript.past.length = 2 ∧ w.KeysDiffer a i) r p := by
  simp only [World.hears, ha, Option.bind_eq_bind, Option.bind_some, n, false_and, if_false]
  exact Option.bind_fun_some _
/-- A reply that passes, at a run that has its table. -/
theorem reply_mem [Bad] {c r p k} {a : PrepRun G} (ha : w.runs[c]? = some a) (h : w.hears c r p = some (.inr k)) (hs : a.transcript.sid = some I)
    (t : w.tables.lookup I = some T) {y} : y ∈ (fixed g (answer Task.plan real (.reply c r p) w s)).support ↔ ∃ v,
      (if Draws a then v ∈ (fixed g ((Moulin.Engine.nth ·) <$> sample (each 64 fun _ => dither a.transcript.task.roundingRow) : X _)).support else v = a.own.2) ∧
      y ∈ (fixed g (World.settle w real c { a with transcript := ⟨a.transcript.task, r :: a.transcript.past⟩, wait := none, own :=
        (⟨a.own.1.named, a.transcript.task.receives a.transcript.past.length a.own.1.received p.received, ∅⟩, v) } k s)).support := by
  have e (v) : heard a r p v = { a with transcript := ⟨a.transcript.task, r :: a.transcript.past⟩, wait := none, own :=
      (⟨a.own.1.named, a.transcript.task.receives a.transcript.past.length a.own.1.received p.received, ∅⟩, v) } := by
    simp only [heard, if_neg (sid_cons hs r).2]
  rw [answer_reply _ _ _ ha h]
  simp only [World.drawn, (sid_cons hs r).1, t, Option.isSome_some, if_true, pure_bind, e]
  split_ifs
  · show y ∈ (fixed g (((fun v => (Moulin.Engine.nth v, s)) <$> sample _ : X _) >>= _)).support ↔ _
    simp only [bind_map_left, Up.fixed_bind, Up.fixed_map, PMF.mem_support_bind_iff, PMF.mem_support_map_iff]
    exact ⟨fun ⟨v, m, u⟩ => ⟨_, ⟨v, m, rfl⟩, u⟩, fun ⟨_, ⟨v, m, rfl⟩, u⟩ => ⟨v, m, u⟩⟩
  · exact ⟨fun u => ⟨_, rfl, u⟩, fun ⟨_, rfl, u⟩ => u⟩
theorem abort_state [Bad] {c} {a : PrepRun G} (ha : w.runs[c]? = some a) : ∃ r, host real (.abort c) (w, s) =
    pure (r, { w with runs := w.runs.set c { a with wait := none } }, s) := ⟨_, by simp only [host, answer, ha]; rfl⟩
end MoulinHelped.Adaptive.Witness.Early
