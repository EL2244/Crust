import Refine.MoulinHelped.Join.Frame
import Refine.MoulinHelped.Join.SoundWire
import Refine.MoulinHelped.Join.Tie
/-! # What a move leaves of the other sessions -/
noncomputable section
namespace Refine.Helped
open Rust hiding le
open Classical Finset Shared.Games Moulin.Proof Common Aeneas.Std moulin_majority
variable {G : MoulinHelped.Setup} {k : MoulinHelped.Kit G} {X : Tables} {Ready : moulin_helped.deposit.Ready → Here G → MoulinHelped.OutputShares → MoulinHelped.ReadyBatch → Prop}
  {Signs : Phases G} {M n : ℕ} {w : World G} {t : Count × List (Seen G)}
  {s : OnState G} {ch : Pick} {u : Fin 2 → Fin 64 → Fin 256}

abbrev rows (w : World G) (s : OnState G) := w.shares.zip (s.1.1.stored.zip s.1.2.2.2.stored)
variable (Ready Signs) in
/-- The move acts at link o alone, and committees, shares and ready batches stay, but for the batch at place z. -/
structure Grown' (ts : List (Seen G)) (z o : Option ℕ) (w : World G) (s : OnState G) (w' : World G) (s' : OnState G) : Prop where
  (framed : Framed o s s') (names : NamesIn s) (seeds : w'.seeds = w.seeds) (committees : w.committees ⊆ w'.committees)
  (rows : rows w s ⊆ rows w' s') (passed : s.1.2.2.1.committed <+: s'.1.2.2.1.committed)
  recs : ∃ new, s'.1.2.2.2.stored = new ++ s.1.2.2.2.stored ∧ (∀ y ∈ new, ∀ y' ∈ s.1.2.2.2.stored, y.1 = y'.1 → y.2.1 ≠ y'.2.1) ∧ new.length ≤ 1
  ready : ∀ (b : ℕ) e bt, z ≠ some b → w.sessions[b]? = some e → e.stands = .ready bt → ∃ e' ∈ w'.sessions[b]?, ∃ bt', e'.stands = .ready bt' ∧
    (Signs.erased bt → Signs.erased bt') ∧ ∀ H keep p, Ready bt H keep p → ∃ p', Ready bt' H keep p' ∧ p'.key = p.key ∧ p'.A = p.A ∧ p'.maskedKey = p.maskedKey
  ids : ∀ e ∈ w.sessions, ∀ i, e.id = some i → ∃ e' ∈ w'.sessions, e'.party = e.party ∧ e'.id = some i
  making : ∀ e' ∈ w'.sessions, e'.stands.Making → ∀ i, e'.id = some i →
    (∃ e ∈ w.sessions, e.party = e'.party ∧ e.id = some i ∧ e.stands.Making) ∨ ∀ e ∈ w.sessions, e.party = e'.party → e.id ≠ some i
  side : ∀ (c : ℕ) l e a r, o ≠ some c → ts[c]? = some r → r.online = true → s.1.1.links[c]? = some l → l.runBelow = .inr e → s.1.2.2.2.runs[e]? = some a →
    a.party = r.party → Rooted a.transcript r.request → s'.1.2.2.2.fast.waits.lookup e = s.1.2.2.2.fast.waits.lookup e ∧
      s'.1.2.2.2.fast.marks.lookup (a.party, a.transcript) = s.1.2.2.2.fast.marks.lookup (a.party, a.transcript)
  signed : ∀ x ∈ w'.signed, x ∈ w.signed ∨ ∀ (c : ℕ) e b, o ≠ some c → w.sessions[c]? = some e → e.stands = .ready b → x.1.party = e.party →
    e.id ≠ some (part x.2 0)
variable (Ready Signs) in
abbrev Grown (ts : List (Seen G)) (o : Option ℕ) := Grown' Ready Signs ts none o
variable {z₀ o : Option ℕ} {w' : World G} {s' : OnState G} {c : ℕ} {e : Session G} {r : Seen G} {δ : Type}

theorem back_append {α : Type} {l new : List α} {i : ℕ} {v : α} (h : v ∈ l.reverse[i]?) : v ∈ (new ++ l).reverse[i]? := by
  rw [List.reverse_append, Option.mem_def, List.getElem?_append_left (List.getElem?_eq_some_iff.1 h).1]; exact h
theorem prefix_at {α : Type} {l l' : List α} (p : l <+: l') {i : ℕ} {v : α} (h : v ∈ l[i]?) : v ∈ l'[i]? := by
  obtain ⟨t, rfl⟩ := p
  rw [Option.mem_def, List.getElem?_append_left (List.getElem?_eq_some_iff.1 h).1]; exact h
variable (g : Grown' Ready Signs t.2 z₀ o w s w' s')
include g
theorem KeyOf.grow {z key} (h : KeyOf w s z key) : KeyOf w' s' z key := let ⟨y, v, m, e⟩ := h; ⟨y, v, g.rows m, e⟩
theorem TaskTie.grow {l} (h : TaskTie w s e l) : TaskTie w' s' e l := by
  refine ⟨h.1, ?_⟩
  have := h.2
  revert this
  cases e.base
  exacts [id, fun ⟨key, a, b⟩ => ⟨key, a.grow g, b⟩]
theorem LinkTie.grow {l} (h : LinkTie w s e r l) : LinkTie w' s' e r l := ⟨h.party, h.task.grow g, h.first, h.id, h.online, h.replies, h.late, h.member⟩
theorem Stores.grow {z y v} (h : Stores X w s z y v) : Stores X w' s' z y v := by
  obtain ⟨new, e, -⟩ := g.recs
  refine ⟨h.party, ?_, ?_, ?_, ?_, let ⟨I, a, b⟩ := h.madeBy; ⟨I, prefix_at g.passed a, b⟩⟩
  · obtain ⟨d, c, x, a1, a2, a3, a4, a5⟩ := h.reads
    exact ⟨d, c, x, g.committees a1, a2, a3, a4, fun i hi => ⟨(Frame.getD_prefix g.framed.pairs (a5 i hi).2 _).trans (a5 i hi).1,
      (a5 i hi).2.trans_le g.framed.pairs.length_le⟩⟩
  · obtain ⟨I, a, b⟩ := h.origin
    exact ⟨I, prefix_at (g.passed.filter _) a, b⟩
  · obtain ⟨v', a, b⟩ := h.root
    exact ⟨v', e ▸ back_append a, b⟩
  · obtain ⟨I, a, ⟨e₀, m₀, p₀, i₀⟩, b⟩ := h.made
    refine ⟨I, prefix_at g.passed a, ?_, fun e' he' p i mk => ?_⟩
    · obtain ⟨e', m, p, i⟩ := g.ids e₀ m₀ _ i₀
      exact ⟨e', m, p.trans p₀, i⟩
    · rcases g.making e' he' mk _ i with ⟨e₁, m, p₁, i₁, mk₁⟩ | u
      exacts [b e₁ m (p₁.trans p) i₁ mk₁, u e₀ m₀ (p₀.trans p.symm) i₀]
theorem Started.grow {x y} (h : Started X w s x y) : Started X w' s' x y :=
  let ⟨a, b, c, ⟨⟨e₀, m₀, p₀, i₀⟩, u⟩, z, hz, key, d, e⟩ := h
  ⟨a, b, c, ⟨let ⟨e', m, p, i⟩ := g.ids e₀ m₀ _ i₀; ⟨e', m, p.trans p₀, i⟩, fun e' he' p i mk =>
    (g.making e' he' mk _ i).elim (fun ⟨e₁, m, p₁, i₁, mk₁⟩ => u e₁ m (p₁.trans p) i₁ mk₁) fun v => v e₀ m₀ (p₀.trans p.symm) i₀⟩, z, hz, key, d.grow g, e⟩
theorem Makes.grow {σ τ : Type} {j} {At : σ → Stage G (Last Unit) → Prop} {share : τ → Option committee.Share} {round confirm}
    (h : Makes k X w j At share round confirm) : Makes k X w' j At share round confirm := by
  obtain ⟨keeps, ends, a, b, c, d⟩ := h
  refine ⟨keeps, ends, g.seeds ▸ a, g.seeds ▸ b, fun y x u => ?_, d⟩
  obtain ⟨s₁, h₁, data, cc, m, v⟩ := c y x u
  exact ⟨s₁, h₁, data, cc, g.committees m, v⟩
variable (hc : o ≠ some c) (hl : c < s.1.1.links.length)
include hc hl
theorem Grown'.link : ∃ l, s.1.1.links[c]? = some l ∧ s'.1.1.links[c]? = some l ∧ ∀ n, l.runBelow = .inr n → s'.1.2.2.2.runs[n]? = s.1.2.2.2.runs[n]? :=
  ⟨_, List.getElem?_eq_getElem hl, let u := g.framed.links c _ hc (List.getElem?_eq_getElem hl); ⟨u.1, u.2.2⟩⟩
theorem Grown'.closed (h : ShutAt c s.1.1) : ShutAt c s'.1.1 := fun l e => by
  obtain ⟨l₀, a, b, -⟩ := g.link hc hl
  cases b.symm.trans e; exact h _ a
theorem Grown'.unkept (h : Unkept c s) : Unkept c s' := fun l n a e u v => by
  obtain ⟨l₀, a₀, b, d⟩ := g.link hc hl
  cases b.symm.trans e; exact h _ n a a₀ u (d n u ▸ v)
theorem Grown'.reporting {key} (h : Reporting c s key) : Reporting c s' key := by
  obtain ⟨l, n, a, f, h1, h2, h3, h4⟩ := h
  obtain ⟨l₀, a₀, b, d⟩ := g.link hc hl
  cases a₀.symm.trans h1
  exact ⟨_, n, a, f, b, h2, (d n h2).trans h3, h4⟩
variable (hr : t.2[c]? = some r)
include hr
theorem Tracks.grow {ready : δ → Option (MoulinHelped.OutputShares × MoulinHelped.ReadyBatch × Bytes)} {st} (h : Tracks X w s ready c e r st) (pr : r.party = e.party) : Tracks X w' s' ready c e r st := by
  obtain ⟨new, en, fresh, -⟩ := g.recs
  have go {f} (h : Tracks X w s ready c e r (.waits f)) : Tracks X w' s' ready c e r (.waits f) := by
    obtain ⟨d, p, l, a1, a2, a3, a4, a5, a6⟩ := h
    obtain ⟨u1, -, u2⟩ := g.framed.links c l hc a4
    refine ⟨d, p, l, a1, g.framed.joined g.names hc a2 (fun v hv => share_grows en hv fun y hy y' hy' u u' => fresh y hy y' hy' (u.trans u'.symm))
      fun l' i a b1 b2 b3 b4 b5 b6 => ?_, g.unkept hc hl a3, u1, a5.grow g, fun l' i a b1 b2 b3 b4 => ?_⟩
    · cases a4.symm.trans b1
      exact g.side c l i a r hc hr (a5.online.2 b5) a4 b3 b4 (b6.trans (a5.party.trans pr.symm)) (a6 l i a a4 b2 b3 b4)
    · cases u1.symm.trans b1; exact a6 l i a a4 b2 b3 ((u2 i b3).symm.trans b4)
  cases st
  exacts [go h, go h, h.imp_right fun h => ⟨g.closed hc hl h.1, g.unkept hc hl h.2⟩]
theorem PhaseTie.grow {σ : Type} {At : Here G → MoulinHelped.OutputShares → MoulinHelped.ReadyBatch → σ → Stage G (Last Bool) → Prop} {b st} (h : PhaseTie X w s Ready Signs At c e r b st)
    (pr : r.party = e.party) (hz : z₀ ≠ some b) : PhaseTie X w' s' Ready Signs At c e r b st := by
  obtain ⟨a1, a2, e₀, h₀, bt, h1, h2⟩ := h
  obtain ⟨e₁, i1, bt', i2, i3, i4⟩ := g.ready b e₀ bt hz h₀ h1
  refine ⟨a1, a2, e₁, i1, bt', i2, h2.imp (.imp_right i3) fun ⟨H, keep, p, p', f, b1, b2, b3, b4, b5, b6, b7⟩ => ?_⟩
  obtain ⟨p'', d1, d2, d3, d4⟩ := i4 H keep p' b2
  exact ⟨H, keep, p, p'', f, b1, d1, d2.trans b3, d3.trans b4, d4.trans b5, b6.grow g hc hl hr pr, b7⟩
/-- A session at which the move does not act stays tied. -/
theorem StandTie.grow (h : StandTie k X w s Ready Signs c e r) (pr : r.party = e.party) (he : w.sessions[c]? = some e) (P : Placed c e r)
    (hz : r.online = true → z₀ ≠ some r.root) : StandTie k X w' s' Ready Signs c e r := by
  obtain ⟨new, en, -⟩ := g.recs
  unfold StandTie at h ⊢
  unfold Placed at P
  revert h P
  rcases hs : e.stands with st | st | st | ⟨st, i⟩ | ⟨st, i⟩ | b | ⟨b, st⟩ | ⟨b, st⟩ | _ <;> dsimp only <;> intro h P
  · obtain ⟨a, At, q, h1, h2, h3, h4⟩ := h
    exact ⟨a, At, q, h1.grow g, h2, h3, h4.grow g hc hl hr pr⟩
  · obtain ⟨a, a', At, q, h1, h2, h3, h4⟩ := h
    exact ⟨a, a', At, q, h1.grow g, h2, h3, h4.grow g hc hl hr pr⟩
  · obtain ⟨a, a', At, q, h1, h2, h3, h4⟩ := h
    exact ⟨a, a', At, q, h1, h2, h3.grow g hc hl hr pr, h4⟩
  · obtain ⟨a, At, h1, f, h2, h3, v, h4, h5, h6⟩ := h
    exact ⟨a, At, g.seeds ▸ h1, f, h2, h3.grow g hc hl hr pr, v, en ▸ back_append h4, h5, g.reporting hc hl h6⟩
  · obtain ⟨a, At, h1, f, h2, h3, v, h4, h5, h6⟩ := h
    exact ⟨a, At, g.seeds ▸ h1, f, h2, h3.grow g hc hl hr pr, v, en ▸ back_append h4, h5, g.reporting hc hl h6⟩
  · refine ⟨h.1, h.2.1, h.2.2.imp_right fun ⟨a', H, keep, p, l, h1, h2, h3, h4, h5, h6, h7, h8⟩ =>
      ⟨a', H, keep, p, l, h1, g.framed.endedL g.names hc h2, g.closed hc hl h3, (g.framed.links c l hc h4).1, h5.grow g, h6, h7, fun x hx u v => ?_⟩⟩
    exact (g.signed x hx).elim (fun m => h8 x m u v) fun m => absurd v (m c e b hc he hs u)
  · exact h.grow g hc hl hr pr (P.2 ▸ hz P.1)
  · exact h.grow g hc hl hr pr (P.2 ▸ hz P.1)
  · exact h.imp_right fun h => ⟨g.closed hc hl h.1, g.unkept hc hl h.2⟩
omit hc hl hr

/-- The tie after a move that starts no online phase, from what the move does at its own link and to the records. -/
theorem Tied.next' (T : Tied k X Ready Signs n w t s) {n' : ℕ} {t' : Count × List (Seen G)} (W : Well k X s') (whole : w'.broke = false)
    (count : t'.1 = w'.count)
    (rosters : s'.1.1.committees = w'.committees.map fun x => (x.1, x.2.1, List.ofFn (X.hashOf "cohort" [x.2.1])))
    (once : (w'.committees.map (·.1)).Nodup)
    (formed : ∀ x ∈ w'.committees, x ∈ w.committees ∨
      CommitteeIs (G := G) x.2.2 x.1 x.2.1 ∧ ∀ j ∈ G.members x.1, j ∉ G.corrupt → keyIn x.2.1 j = (k.K.gen (w.seeds (k.host j))).1)
    (links : s'.1.1.links.length = w'.sessions.length) (seen : t'.2.length = w'.sessions.length)
    (sessions : ∀ (c : ℕ) e r, w'.sessions[c]? = some e → t'.2[c]? = some r → (o ≠ some c ∧ w.sessions[c]? = some e ∧ t.2[c]? = some r) ∧ (r.online = true → z₀ ≠ some r.root) ∨
      r.party = e.party ∧ r.task = e.task ∧ r.id = e.id ∧ e.party ∉ G.corrupt ∧ StandTie k X w' s' Ready Signs c e r)
    (distinct : ∀ (c c' : ℕ) e e', w'.sessions[c]? = some e → w'.sessions[c']? = some e' → e.stands.Making → e'.party = e.party →
      e'.id = e.id → e.id ≠ none → c' = c)
    (lengths : s'.1.1.stored.length = w'.shares.length ∧ s'.1.2.2.2.stored.length = w'.shares.length)
    (stores : ∀ x ∈ rows w' s', x ∈ rows w s ∨ Stores X w' s' x.1 x.2.1 x.2.2)
    (started : List.Forall₂ (Started X w' s') w'.signed s'.1.2.2.2.sessions)
    (tags : ∀ τ ∈ s'.1.2.2.2.tags, τ ∈ s.1.2.2.2.tags ∨ Cored.Dull τ ∨ ∃ e ∈ w'.signed, e.1.party = τ.1 ∧ OpensOn τ.2.1 e.2)
    (signed : w.signed ⊆ w'.signed) (reports : s.1.2.2.2.reports ⊆ s'.1.2.2.2.reports)
    (reported : ∀ i ∈ w'.reported, i ∈ w.reported ∨ ∃ v ∈ s'.1.2.2.2.stored.reverse[i]?, (v.1, v.2.1) ∈ s'.1.2.2.2.reports)
    (runs : s'.1.2.2.1.runs.length ≤ n') (led : s'.1.2.2.1.runs.countP (fun a => a.transcript.task.IsLeader a.party ∧ a.transcript.task.cap.1 = 0) ≤ w'.count.led)
    (rings : s'.2.2.2.length ≤ 256 * w'.count.keying) (met : s'.1.2.2.2.attemptsSpent ≤ 256 * n') (extra : Extra w' t'.2 s') :
    Tied k X Ready Signs n' w' t' s' := by
  obtain ⟨new, en, fresh, one⟩ := g.recs
  refine ⟨W, whole, g.framed.seeds.trans (T.seeds.trans g.seeds.symm), count, rosters, once, fun x hx => ?_, links, seen, fun c e r he hr => ?_, distinct,
    lengths, fun x hx => (stores x hx).elim (fun m => (T.stores x m).grow g) id,
    en ▸ List.pairwise_append.2 ⟨by rcases new with _ | ⟨_, _ | _⟩ <;> simp at one ⊢, T.single, fresh⟩, started, fun τ hτ => ?_, fun i hi => ?_, runs, led, rings, met, extra⟩
  · rw [g.seeds]; exact (formed x hx).elim (T.formed x) id
  · refine (sessions c e r he hr).elim (fun ⟨⟨a, b, d⟩, v⟩ => ?_) id
    obtain ⟨h1, h2, h3, h4, h5⟩ := T.sessions c e r b d
    exact ⟨h1, h2, h3, h4, h5.grow g a (T.links ▸ (List.getElem?_eq_some_iff.1 b).1) d h1 b (T.extra.placed c e r b d) v⟩
  · refine (tags τ hτ).elim (fun m => (T.tags τ m).imp_right fun ⟨e, he, u⟩ => ⟨e, signed he, u⟩) id
  · refine (reported i hi).elim (fun m => ?_) id
    obtain ⟨v, a, b⟩ := T.reported i m
    exact ⟨v, en ▸ back_append a, reports b⟩
omit g
theorem Tied.next (T : Tied k X Ready Signs n w t s) (g : Grown Ready Signs t.2 o w s w' s') {n' : ℕ} {t' : Count × List (Seen G)} (W : Well k X s') (whole : w'.broke = false)
    (count : t'.1 = w'.count)
    (rosters : s'.1.1.committees = w'.committees.map fun x => (x.1, x.2.1, List.ofFn (X.hashOf "cohort" [x.2.1])))
    (once : (w'.committees.map (·.1)).Nodup)
    (formed : ∀ x ∈ w'.committees, x ∈ w.committees ∨
      CommitteeIs (G := G) x.2.2 x.1 x.2.1 ∧ ∀ j ∈ G.members x.1, j ∉ G.corrupt → keyIn x.2.1 j = (k.K.gen (w.seeds (k.host j))).1)
    (links : s'.1.1.links.length = w'.sessions.length) (seen : t'.2.length = w'.sessions.length)
    (sessions : ∀ (c : ℕ) e r, w'.sessions[c]? = some e → t'.2[c]? = some r → o ≠ some c ∧ w.sessions[c]? = some e ∧ t.2[c]? = some r ∨
      r.party = e.party ∧ r.task = e.task ∧ r.id = e.id ∧ e.party ∉ G.corrupt ∧ StandTie k X w' s' Ready Signs c e r)
    (distinct : ∀ (c c' : ℕ) e e', w'.sessions[c]? = some e → w'.sessions[c']? = some e' → e.stands.Making → e'.party = e.party →
      e'.id = e.id → e.id ≠ none → c' = c)
    (lengths : s'.1.1.stored.length = w'.shares.length ∧ s'.1.2.2.2.stored.length = w'.shares.length)
    (stores : ∀ x ∈ rows w' s', x ∈ rows w s ∨ Stores X w' s' x.1 x.2.1 x.2.2)
    (started : List.Forall₂ (Started X w' s') w'.signed s'.1.2.2.2.sessions)
    (tags : ∀ τ ∈ s'.1.2.2.2.tags, τ ∈ s.1.2.2.2.tags ∨ Cored.Dull τ ∨ ∃ e ∈ w'.signed, e.1.party = τ.1 ∧ OpensOn τ.2.1 e.2)
    (signed : w.signed ⊆ w'.signed) (reports : s.1.2.2.2.reports ⊆ s'.1.2.2.2.reports)
    (reported : ∀ i ∈ w'.reported, i ∈ w.reported ∨ ∃ v ∈ s'.1.2.2.2.stored.reverse[i]?, (v.1, v.2.1) ∈ s'.1.2.2.2.reports)
    (runs : s'.1.2.2.1.runs.length ≤ n') (led : s'.1.2.2.1.runs.countP (fun a => a.transcript.task.IsLeader a.party ∧ a.transcript.task.cap.1 = 0) ≤ w'.count.led)
    (rings : s'.2.2.2.length ≤ 256 * w'.count.keying) (met : s'.1.2.2.2.attemptsSpent ≤ 256 * n') (extra : Extra w' t'.2 s') :
    Tied k X Ready Signs n' w' t' s' :=
  T.next' g W whole count rosters once formed links seen (fun c e r a b => (sessions c e r a b).imp_left fun h => ⟨h, fun _ => nofun⟩) distinct
    lengths stores started tags signed reports reported runs led rings met extra
/-- The records of the relay and the sessions stay as they are, and new messages of short phases answer replies. -/
theorem Extra.same {ts : List (Seen G)} (h : Extra w ts s) (ses : w'.sessions = w.sessions) (sg : w'.signed = w.signed)
    (mk : ∀ y ∈ s'.1.2.2.2.fast.marks, y ∈ s.1.2.2.2.fast.marks ∨ ∀ r ∈ y.1.2.past.head?, r.request.1 = []) : Extra w' ts s' :=
  ⟨ses ▸ h.placed, ses ▸ h.sole, h.asked, sg ▸ h.logged, fun y hy => (mk y hy).elim (fun m => sg ▸ h.marks y m) .inl⟩
/-- Session c takes the state e' and the record r'. -/
theorem Extra.put {ts : List (Seen G)} (h : Extra w ts s) {e' : Session G} {r' : Seen G} (he : w.sessions[c]? = some e) (hr : ts[c]? = some r)
    (ses : w'.sessions = w.sessions.set c e') (sg : w'.signed = w.signed) (P : Placed c e' r')
    (pr : r'.party = r.party ∧ r'.online = r.online ∧ r'.request = r.request)
    (sole : ∀ b, e'.stands = .ready b → ∀ (c' : ℕ) x b', c' ≠ c → w.sessions[c']? = some x → x.stands = .ready b' → x.party = e'.party → x.id ≠ e'.id)
    (mk : ∀ y ∈ s'.1.2.2.2.fast.marks, y ∈ s.1.2.2.2.fast.marks ∨ ∀ r ∈ y.1.2.past.head?, r.request.1 = []) : Extra w' (ts.set c r') s' := by
  have at' {α : Type} {l : List α} {a b x : α} {i : ℕ} (h : l[c]? = some a) (e : (l.set c b)[i]? = some x) : i = c ∧ x = b ∨ i ≠ c ∧ l[i]? = some x := by
    by_cases v : c = i
    · subst v; rw [List.getElem?_set_self (List.getElem?_eq_some_iff.1 h).1] at e; exact .inl ⟨rfl, (Option.some.inj e).symm⟩
    · exact .inr ⟨Ne.symm v, (List.getElem?_set_ne v).symm.trans e⟩
  have old {i : ℕ} {x : Seen G} (hx : (ts.set c r')[i]? = some x) : ∃ y : Seen G, ts[i]? = some y ∧ x.party = y.party ∧ x.online = y.online ∧ x.request = y.request := by
    rcases at' hr hx with ⟨rfl, rfl⟩ | ⟨-, v⟩
    exacts [⟨r, hr, pr⟩, ⟨x, v, rfl, rfl, rfl⟩]
  refine ⟨fun i x y hx hy => ?_, fun i i' x x' b b' hx hx' q q' p d => ?_, fun i i' x x' hx hx' q q' p d => ?_, fun x hx q => ?_,
    fun y hy => (mk y hy).elim (fun m => sg ▸ h.marks y m) .inl⟩
  · rcases at' he (ses ▸ hx) with ⟨rfl, rfl⟩ | ⟨v, a⟩ <;> rcases at' hr hy with ⟨u, rfl⟩ | ⟨u, b⟩
    exacts [P, absurd rfl u, absurd u v, h.placed i x y a b]
  · rcases at' he (ses ▸ hx) with ⟨rfl, rfl⟩ | ⟨v, a⟩ <;> rcases at' he (ses ▸ hx') with ⟨u, rfl⟩ | ⟨u, a'⟩
    exacts [u, absurd d (sole b q i' x' b' u a' q' p), absurd d.symm (sole b' q' i x b v a q p.symm), h.sole i i' x x' b b' a a' q q' p d]
  · obtain ⟨y, a1, a2, a3, a4⟩ := old hx
    obtain ⟨y', b1, b2, b3, b4⟩ := old hx'
    exact h.asked i i' y y' a1 b1 (a3 ▸ q) (b3 ▸ q') (b2.symm.trans (p.trans a2)) (b4.symm.trans (d.trans a4))
  · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hx
    obtain ⟨y, a1, a2, a3, a4⟩ := old hi
    rw [sg, a2, a4]; exact h.logged y (List.mem_of_getElem? a1) (a3 ▸ q)
/-- A new session that is no online phase and holds no ready batch. -/
theorem Extra.start {ts : List (Seen G)} (h : Extra w ts s) (len : ts.length = w.sessions.length) {e' : Session G} {r' : Seen G}
    (ses : w'.sessions = w.sessions ++ [e']) (sg : w'.signed = w.signed) (P : Placed w.sessions.length e' r') (off : r'.online = false)
    (nr : ∀ b, e'.stands ≠ .ready b) (mk : s'.1.2.2.2.fast = s.1.2.2.2.fast) : Extra w' (ts ++ [r']) s' := by
  have at' {α : Type} {l : List α} {b x : α} {i : ℕ} (e : (l ++ [b])[i]? = some x) : i = l.length ∧ x = b ∨ i < l.length ∧ l[i]? = some x := by
    rw [List.getElem?_append] at e
    split at e
    · exact .inr ⟨‹_›, e⟩
    · obtain ⟨v, rfl⟩ := List.getElem?_eq_some_iff.1 e
      exact .inl ⟨by simp at v; omega, by simp⟩
  refine ⟨fun i x y hx hy => ?_, fun i i' x x' b b' hx hx' q q' p d => ?_, fun i i' x x' hx hx' q q' p d => ?_, fun x hx q => ?_, mk ▸ sg ▸ h.marks⟩
  · rcases at' (ses ▸ hx) with ⟨rfl, rfl⟩ | ⟨v, a⟩ <;> rcases at' hy with ⟨u, rfl⟩ | ⟨u, b⟩
    exacts [P, by omega, by omega, h.placed i x y a b]
  · rcases at' (ses ▸ hx) with ⟨-, rfl⟩ | ⟨-, a⟩ <;> rcases at' (ses ▸ hx') with ⟨-, rfl⟩ | ⟨-, a'⟩
    exacts [absurd q (nr b), absurd q (nr b), absurd q' (nr b'), h.sole i i' x x' b b' a a' q q' p d]
  · rcases at' hx with ⟨-, rfl⟩ | ⟨-, a⟩ <;> rcases at' hx' with ⟨-, rfl⟩ | ⟨-, a'⟩
    exacts [(nomatch off.symm.trans q), (nomatch off.symm.trans q), (nomatch off.symm.trans q'), h.asked i i' x x' a a' q q' p d]
  · rcases List.mem_append.1 hx with m | m
    exacts [sg ▸ h.logged x m q, nomatch (List.mem_singleton.1 m ▸ off).symm.trans q]

/-- A move that starts no online phase keeps the game's state well. -/
theorem Well.move (W : Well k X s) (x : MoulinHelped.ByteMove G) (hx : ¬ x matches .sign ..) (f : Feed) (s' : OnState G)
    (e : s' = joined (wireAt k X ch x s.1.1 (s.1.2.2, s.2) f).2.1) (barred : s'.1.1.barred = s.1.1.barred) (wirePk : s'.1.1.pk = s.1.1.pk)
    (safePk : s'.2.1.pk = s.2.1.pk) : Well k X s' ∧ Framed (movedAt x) s s' ∧ Cored.Later s.1.2.2 s'.1.2.2 := by
  have F := wire_framed k X ch W.apart W.names x f
  have S := Cored.wire_sound (k := k) (ch := ch) x hx s.1.1 (s.1.2.2, s.2) f W.sound
  subst e
  exact ⟨⟨F.1, F.2.1, coreBare_wire k X ch W.bare x f, S.1, barred.trans W.barred, wirePk.trans (F.2.2.seeds ▸ W.wirePk),
    safePk.trans (F.2.2.seeds ▸ W.safePk)⟩, F.2.2, S.2⟩
/-- The state with the source's count set. -/
def hedged (s : OnState G) (n : ℕ) : OnState G := (s.1, { s.2.1 with hedge := ([], n) }, s.2.2)
theorem real_hedge (n : ℕ) (f : Feed) : realAt k X ch (.hedge [] n) s f = (some [], hedged s n, f) := rfl
theorem Framed.refl' (o) (s : OnState G) : Framed o s s :=
  ⟨fun _ _ _ h => ⟨h, fun _ _ => rfl, fun _ _ => rfl⟩, le_rfl, List.prefix_refl _, List.prefix_refl _, List.prefix_refl _, rfl, fun _ => ⟨rfl, rfl, rfl⟩⟩
/-- A move that leaves the sessions' ready batches, identifiers and shares. -/
theorem Grown.of_framed (F : Framed o s s') (N : NamesIn s) (seeds : w'.seeds = w.seeds) (com : w.committees ⊆ w'.committees)
    (shares : w'.shares = w.shares) (r1 : s'.1.1.stored = s.1.1.stored) (r2 : s'.1.2.2.2.stored = s.1.2.2.2.stored)
    (passed : s.1.2.2.1.committed <+: s'.1.2.2.1.committed) (ses : w'.sessions = w.sessions) (side : s'.1.2.2.2.fast = s.1.2.2.2.fast)
    (sg : w'.signed = w.signed) : Grown Ready Signs t.2 o w s w' s' :=
  ⟨F, N, seeds, com, by unfold rows; rewrite [shares, r1, r2]; exact fun _ h => h, passed, ⟨[], r2, nofun, Nat.zero_le _⟩,
    fun b e bt _ a d => ⟨e, ses ▸ a, bt, d, id, fun _ _ p h => ⟨p, h, rfl, rfl, rfl⟩⟩, fun e h i a => ⟨e, ses ▸ h, rfl, a⟩,
    fun e h m i a => .inl ⟨e, ses ▸ h, rfl, a, m⟩, fun _ _ _ _ _ _ _ _ _ _ _ _ _ => side ▸ ⟨rfl, rfl⟩, fun _ h => .inl (sg ▸ h)⟩
/-- The tie holds of a state that differs in what no session reads, and for a larger count of messages. -/
theorem Tied.same (T : Tied k X Ready Signs n w t s) {n' : ℕ} (hn : n ≤ n') (W : Well k X s') (F : Framed none s s') (e1 : s'.1 = s.1)
    (e2 : s'.2.2 = s.2.2) : Tied k X Ready Signs n' w t s' := by
  have g : Grown Ready Signs t.2 none w s w s' := .of_framed F T.well.names rfl (fun _ h => h) rfl (by rw [e1]) (by rw [e1]) (by rw [e1]) rfl (by rw [e1]) rfl
  refine T.next g W T.whole T.count (e1 ▸ T.committees) T.once (fun _ h => .inl h) (e1 ▸ T.links) T.seen (fun c e r a b => .inl ⟨nofun, a, b⟩)
    T.distinct (e1 ▸ T.lengths) (fun x h => .inl (by unfold rows at h ⊢; rwa [e1] at h)) (e1 ▸ T.started.imp fun _ _ h => h.grow g)
    (fun τ h => .inl (e1 ▸ h)) (fun _ h => h) (by rewrite [e1]; exact fun _ h => h) (fun _ h => .inl h) (e1 ▸ T.runs.trans hn) (e1 ▸ T.led) (e2 ▸ T.rings)
    (e1 ▸ T.met.trans (by omega)) (T.extra.same rfl rfl fun _ h => .inl (e1 ▸ h))
theorem Tied.more (T : Tied k X Ready Signs n w t s) : Tied k X Ready Signs (n + 1) w t s :=
  T.same (Nat.le_succ n) T.well (.refl' _ _) rfl rfl
theorem Tied.hedged (T : Tied k X Ready Signs n w t s) (m : ℕ) : Tied k X Ready Signs n w t (Helped.hedged s m) :=
  have W := T.well
  T.same le_rfl ⟨W.apart, W.names, W.bare, W.sound, W.barred, W.wirePk, W.safePk⟩
    ⟨fun _ _ _ h => ⟨h, fun _ _ => rfl, fun _ _ => rfl⟩, le_rfl, List.prefix_refl _, List.prefix_refl _, List.prefix_refl _, rfl, fun _ => ⟨rfl, rfl, rfl⟩⟩ rfl rfl
/-- The world goes on with the value that a claim describes. -/
theorem World.after_spec {β : Type} {x : Result β} {P : β → Prop} (h : WP.spec x P) (f : β → Option Bytes × World G) :
    ∃ v, P v ∧ w.after x f = f v := by
  obtain ⟨v, e, p⟩ := WP.spec_imp_exists h
  refine ⟨v, p, ?_⟩
  have a : ∃ y, x = .ok y := ⟨v, e⟩
  unfold World.after
  rw [dif_pos a]
  exact congrArg f (Result.ok_injective (a.choose_spec.symm.trans e))
theorem after_ok {β : Type} (v : β) (f : β → Option Bytes × World G) : w.after (.ok v) f = f v := by
  obtain ⟨_, rfl, e⟩ := w.after_spec (x := .ok v) (P := (· = v)) ((WP.spec_ok _).2 rfl) f
  exact e
theorem bytes_of_slice (bits : System.Platform.numBits = 64) {y : Bytes} (h : y.length < 2 ^ 60) : bytes (slice y).val = y := by
  have m : 2 ^ 60 ≤ Usize.max := by
    have := Usize.max_def; have := Usize.numBits_def; simp_all [UScalarTy.numBits]
  simp only [slice, Slice.from_val]
  rw [List.take_of_length_le (by simp; omega), bytes_unbytes]
end Refine.Helped
