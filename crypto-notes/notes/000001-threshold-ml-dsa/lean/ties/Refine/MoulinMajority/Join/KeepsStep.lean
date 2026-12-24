import Refine.MoulinMajority.Join.KeepsFacts
import Refine.MoulinMajority.Join.ReplyKeeps
open MoulinMajority
/-! # The tie after a reply that the relay passes on -/
noncomputable section
namespace Refine.Moulin
open Rust hiding le
open Classical Finset Shared.Games Moulin.Proof Common Aeneas.Std moulin_majority
variable {G : Setup} {k : Kit G} {X : Tables} {Ready : sign.Batch → Here G → OutputShares → ReadyBatch → Prop}
  {Signs : Here G → OutputShares → ReadyBatch → sign.Signing → Stage G (Last Bool) → Prop} {M n : ℕ} {w : World G} {t : Count × List (Seen G)}
  {s : OnState G} {ch : Pick} {u : Fin 2 → Fin 64 → Fin 256}

variable {c : ℕ} {e : Session G} {r : Seen G} {y : Bytes} {δ : Type} {ready : δ → Option (OutputShares × ReadyBatch)}

/-- The game's move on the reply y at link c. -/
abbrev replyAt (k : Kit G) (X : Tables) (ch : Pick) (u : Fin 2 → Fin 64 → Fin 256) (s : OnState G) (c : ℕ) (y : Bytes) :=
  wireAt k X ch (.reply c (unframe y).1 (unframe y).2) s.1.1 (s.1.2.2, s.2) ⟨List.ofFn u, 0⟩
/-- The tie after a reply at session c, from its new state and the new share, if any. -/
theorem Tied.replied (T : Tied k X Ready Signs n w t s) (he : w.sessions[c]? = some e) (hr : t.2[c]? = some r) (nr : ∀ b, e.stands ≠ .ready b)
    {w' : World G} {e' : Session G} {r' : Seen G} {s' : OnState G} (hs : s' = joined (replyAt k X ch u s c y).2.1)
    (hw : w'.seeds = w.seeds ∧ w'.committees = w.committees ∧ w'.signed = w.signed ∧ w'.count = w.count ∧ w'.broke = w.broke ∧
      w'.sessions = w.sessions.set c e')
    (pe : e'.party = e.party ∧ e'.task = e.task) (pr : r'.party = r.party ∧ r'.task = r.task ∧ r'.id = e'.id)
    (ids : e'.id = e.id ∨ e.id = none ∧ ∃ i, e'.id = some i ∧ ∀ x ∈ w.sessions, x.party = e.party → x.id ≠ some i)
    (mk : e'.stands.Making → e.stands.Making)
    (recs : w'.shares = w.shares ∧ s'.1.1.stored = s.1.1.stored ∧ s'.1.2.2.2.stored = s.1.2.2.2.stored ∨ ∃ z a v, w'.shares = z :: w.shares ∧
      s'.1.1.stored = a :: s.1.1.stored ∧ s'.1.2.2.2.stored = v :: s.1.2.2.2.stored ∧ (∀ v' ∈ s.1.2.2.2.stored, v.1 = v'.1 → v.2.1 ≠ v'.2.1) ∧
      (Grown Ready (some c) w s w' s' → Stores X w' s' z a v))
    (reported : ∀ i ∈ w'.reported, i ∈ w.reported ∨ ∃ v ∈ s'.1.2.2.2.stored.reverse[i]?, (v.1, v.2.1) ∈ s'.1.2.2.2.reports)
    (stand : Grown Ready (some c) w s w' s' → StandTie k X w' s' Ready Signs c e' r') :
    Tied k X Ready Signs (n + 1) w' (t.1, t.2.set c r') s' := by
  obtain ⟨w1, w2, w3, w4, w5, w6⟩ := hw
  obtain ⟨k1, k2, k3, -, new, k4⟩ := wire_reply_keeps k X ch T.well.bare c (unframe y).1 (unframe y).2 ⟨List.ofFn u, 0⟩
  obtain ⟨b1, b2, b3, b4⟩ := wire_reply_below k X ch T.well.bare c (unframe y).1 (unframe y).2 ⟨List.ofFn u, 0⟩
  have F₀ := ((wire_framed k X ch T.well.apart T.well.names (.reply c (unframe y).1 (unframe y).2) ⟨List.ofFn u, 0⟩).2.2.wire rfl)
  obtain ⟨W, F, La⟩ := T.well.move (ch := ch) (.reply c (unframe y).1 (unframe y).2) nofun ⟨List.ofFn u, 0⟩ _ rfl F₀.2.2 F₀.1 b4
  rw [← hs] at k1 k2 k3 k4 b1 b2 b3 F₀ W F La
  obtain ⟨h1, h2, h3, h4, -⟩ := T.sessions c e r he hr
  have lt := (List.getElem?_eq_some_iff.1 he).1
  have at_c : w'.sessions[c]? = some e' := by rw [w6, List.getElem?_set_self lt]
  have other {a : ℕ} (v : c ≠ a) : w'.sessions[a]? = w.sessions[a]? := by rw [w6, List.getElem?_set_ne v]
  have g : Grown Ready (some c) w s w' s' := by
    refine ⟨F, T.well.names, w1, w2 ▸ fun _ h => h, ?_, La.1, ?_, fun b x bt H keep p a d h => ⟨x, ?_, bt, p, d, h, rfl, rfl, rfl⟩,
      fun x h i a => ?_, fun x h m i a => ?_⟩
    · unfold rows
      rcases recs with ⟨a1, a2, a3⟩ | ⟨_, _, _, a1, a2, a3, -⟩ <;> rewrite [a1, a2, a3]
      exacts [fun _ h => h, List.subset_cons_self _ _]
    · rcases recs with ⟨-, -, a3⟩ | ⟨_, _, v, -, -, a3, a4, -⟩
      exacts [⟨[], a3, nofun, Nat.zero_le _⟩, ⟨[v], a3, fun _ h => List.mem_singleton.1 h ▸ a4, le_rfl⟩]
    · exact (other fun v => by subst v; cases he.symm.trans a; exact nr _ d).trans a
    · obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 h
      by_cases v : c = j
      · subst v; cases he.symm.trans hj
        exact ⟨e', List.mem_of_getElem? at_c, pe.1, ids.elim (·.trans a) fun z => nomatch z.1.symm.trans a⟩
      · exact ⟨x, List.mem_of_getElem? ((other v).trans hj), rfl, a⟩
    · rcases List.mem_or_eq_of_mem_set (w6 ▸ h) with h | rfl
      · exact .inl ⟨x, h, rfl, a, m⟩
      · rcases ids with i₁ | ⟨-, i', i₁, i₂⟩
        · exact .inl ⟨e, List.mem_of_getElem? he, pe.1.symm, i₁.symm.trans a, mk m⟩
        · cases i₁.symm.trans a
          exact .inr fun x hx p => i₂ x hx (p.trans pe.1)
  refine T.next g W (w5.trans T.whole) (T.count.trans w4.symm) (by rw [w2]; exact F₀.2.1.trans T.committees) (w2 ▸ T.once) (fun _ h => .inl (w2 ▸ h))
    (by rw [w6, List.length_set, k1, T.links]) (by rw [w6, List.length_set, List.length_set, T.seen]) (fun a x z hx hz => ?_)
    (fun a a' x x' hx hx' m p i ne => ?_) ?_ (fun x h => ?_) (by rw [w3, k2]; exact T.started.imp fun _ _ h => h.grow g)
    (fun τ h => (La.2 τ h).imp_right .inl) (w3 ▸ fun _ h => h) (k4 ▸ List.subset_append_right _ _) reported
    ((b1.le.trans T.runs).trans (Nat.le_succ _)) (w4 ▸ (b2 fun j t => decide (t.IsLeader j ∧ t.cap.1 = 0)).le.trans T.led) (by rw [b3, w4]; exact T.rings)
    (k3 ▸ T.met.trans (by omega))
  · by_cases v : c = a
    · subst v; cases at_c.symm.trans hx; cases set_self hr hz
      exact .inr ⟨pr.1.trans (h1.trans pe.1.symm), pr.2.1.trans (h2.trans pe.2.symm), pr.2.2, pe.1 ▸ h4, stand g⟩
    · exact .inl ⟨fun z => v (Option.some.inj z), (other v).symm.trans hx, (List.getElem?_set_ne v).symm.trans hz⟩
  · by_cases v : c = a <;> by_cases v' : c = a'
    · exact v'.symm.trans v
    · subst v; cases at_c.symm.trans hx
      rw [other v'] at hx'
      rcases ids with i₁ | ⟨-, i', i₁, i₂⟩
      · exact T.distinct c a' e x' he hx' (mk m) (p.trans pe.1) (i.trans i₁) (i₁ ▸ ne)
      · exact absurd (i.trans i₁) (i₂ x' (List.mem_of_getElem? hx') (p.trans pe.1))
    · subst v'; cases at_c.symm.trans hx'
      rw [other v] at hx
      rcases ids with i₁ | ⟨-, i', i₁, i₂⟩
      · exact T.distinct a c x e hx he m (pe.1.symm.trans p) (i₁.symm.trans i) ne
      · exact absurd (i.symm.trans i₁) (i₂ x (List.mem_of_getElem? hx) (p.symm.trans pe.1))
    · exact T.distinct a a' x x' ((other v).symm.trans hx) ((other v').symm.trans hx') m p i ne
  · rcases recs with ⟨a1, a2, a3⟩ | ⟨_, _, _, a1, a2, a3, -⟩ <;> rw [a1, a2, a3]
    exacts [T.lengths, by simpa using T.lengths]
  · unfold rows at h ⊢
    rcases recs with ⟨a1, a2, a3⟩ | ⟨_, _, _, a1, a2, a3, -, a5⟩ <;> rw [a1, a2, a3] at h
    · exact .inl h
    · exact (List.mem_cons.1 h).elim (fun v => .inr (v ▸ a5 g)) .inl

theorem TaskTie.batch {l} (h : TaskTie w s e l) (nk : ¬ Keying e.task) : l.task.attempts ≠ 0 ∧ (l.n ≤ 2 → let attempts := ((part e.task 2).headD 0).val
    l.task.audits = (if part e.task 1 = [4] then max 4 (attempts / 4) else attempts) ∧ l.task.attempts = attempts ∧ l.task.receiverList = []) := by
  have := h.2
  revert this
  rcases e.base with _ | z
  · exact fun a => absurd (.inl a.2) nk
  rintro ⟨key, -, ⟨_, _, -, b⟩ | ⟨S, ⟨K, kk, ww⟩, b, ok, -, -, d1, d2⟩⟩
  · exact absurd (.inr b) nk
  have k4 : 4 ≤ K := ok.2.2.2.1
  refine ⟨by rcases b with b | b <;> [rw [b]; rw [b.1]] <;> [skip; cases kk] <;> (show K ≠ 0; omega), fun hn => ?_⟩
  obtain b : l.task = _ := b.resolve_right fun v => by omega
  dsimp only at d1 d2 ⊢
  rw [b, d1]
  refine ⟨?_, rfl, by simp [Task.receiverList, Task.receivers]⟩
  show (if kk = 0 then K else max 4 (K / 4)) = _
  by_cases v : kk = 0
  · rw [if_pos v, if_neg fun a => d2.1 a v]
  · rw [if_neg v, if_pos (d2.2 v)]
theorem LinkTie.old {l} (h : LinkTie w s e r l) (nk : ¬ Keying e.task) : l.party ∈ l.task.parties := by
  have m := h.member
  have := (h.task.batch nk).1
  revert m this
  rcases l.task with _ | _ | _ <;> first | exact fun a => absurd rfl a | exact fun _ a => absurd rfl a | exact fun a _ => by simpa [Task.receivers] using a | exact fun _ a => by simpa [Task.receivers] using a
theorem TaskTie.move {l l' : Link G} {e' : Session G} (h : TaskTie w s e l) (a : e'.party = e.party) (b : e'.task = e.task) (d : e'.base = e.base)
    (p : l'.parts = l.parts) (m : l'.task = l.task ∧ l'.n = l.n + 1 ∨ l.task.slots ≠ 0 ∧ l'.task = l.task.afterCommit ∧ l'.n = 17) : TaskTie w s e' l' := by
  obtain ⟨_, _, base, _, _⟩ := e; obtain ⟨_, _, _, _, _⟩ := e'
  dsimp only at a b d; subst a b; obtain rfl := d.symm
  refine ⟨p ▸ h.1, ?_⟩
  have := h.2
  revert this
  cases base
  · rintro ⟨u, v⟩
    rcases m with m | m
    exacts [⟨m.1.trans u, v⟩, absurd (u ▸ rfl) m.1]
  rintro ⟨key, z, ⟨S, ρ, u, v⟩ | ⟨S, K, u, v⟩⟩
  · rcases m with m | m
    exacts [⟨key, z, .inl ⟨S, ρ, m.1.trans u, v⟩⟩, absurd (u ▸ rfl) m.1]
  refine ⟨key, z, .inr ⟨S, K, ?_, v⟩⟩
  rcases m with m | m <;> rcases u with u | u
  · exact .inl (m.1.trans u)
  · exact .inr ⟨m.1.trans u.1, by omega⟩
  · exact .inr ⟨u ▸ m.2.1, by omega⟩
  · refine absurd ?_ m.1
    rw [u.1]; rcases K with ⟨_, _ | _, _⟩ <;> rfl

/-- What a reply at a live link shows through the relay, and how the link stands after it, by the session's step o. -/
def Replied (X : Tables) (ready : δ → Option (OutputShares × ReadyBatch)) (w : World G) (s s' : OnState G) (c : ℕ) (e : Session G) (r' : Seen G)
    (id : Bytes) (out : Option Bytes) : Outcome G (Last δ) → Prop
  | .wait m f _ => out = some (m.getD []) ∧ ∀ w' e', (∀ l, TaskTie w s e' l → TaskTie w' s' e' l) → e'.party = e.party → e'.task = e.task → e'.base = e.base →
      e'.id = some id → Tracks X w' s' ready c e' r' (.waits f)
  | .done (.ok (v, H)) _ => out = some ((shown v).getD []) ∧ r'.dropped = false ∧ ShutAt c s'.1.1 ∧ ((∀ a, v = .done a → ready a = none) → Unkept c s') ∧
      ∀ a keep p, v = .done a → ready a = some (keep, p) → EndedL s' c H keep (some p) ∧ ∃ l', s'.1.1.links[c]? = some l' ∧ 3 ≤ l'.n ∧
        ∀ w' e', (∀ l, TaskTie w s e' l → TaskTie w' s' e' l) → e'.party = e.party → e'.task = e.task → e'.base = e.base →
          e'.id = some id → LinkTie w' s' e' r' l'
  | .done (.error h) L => (∀ a, Names a h L → heard a = out) ∧ (r'.dropped = true ∨ ShutAt c s'.1.1 ∧ Unkept c s')
theorem reply_facts (E : Env k X Ready Signs M) (T : Tied k X Ready Signs n w t s) (he : w.sessions[c]? = some e) (hr : t.2[c]? = some r)
    (live : r.dropped = false) {p : Paused G (Last δ)} {l : Link G} (J : Joined k.K ready s c p) (U : Unkept c s) (hl : s.1.1.links[c]? = some l)
    (LT : LinkTie w s e r l) (hH : HostIs k (lineOf k w e.party 3 u).host e.party (s.1.2.2, s.2) ⟨List.ofFn u, 0⟩) :
    let g := replyAt k X ch u s c y
    Replied X ready w s (joined g.2.1) c e (seenBy X r y g.1) (idBy X r y) (relayShows r (servedBy X r (idBy X r y) y) g.1)
      (next X (p.prog (some (unframe y))) (lineOf k w e.party 3 u)) := by
  obtain ⟨p1, p2, p3, -⟩ := T.sessions c e r he hr
  obtain ⟨l₀, h₀, hS, op, ok⟩ := J.link
  cases hl.symm.trans h₀
  have sH : p.H.l.party = e.party := hS.party.symm.trans LT.party
  have hH' : HostIs k (lineOf k w e.party 3 u).host p.H.l.party (s.1.2.2, s.2) ⟨List.ofFn u, 0⟩ := by rw [sH]; exact hH
  have one : 1 ≤ (⟨List.ofFn u, 0⟩ : Feed).u.length := by simp
  have AG := J.reply k X ch ⟨E.kem⟩ T.well.bare (unframe y).1 (unframe y).2 _ _ none hH' one
  have BK := (J.booked k X ch T.well.bare (unframe y).1 (unframe y).2 (lineOf k w e.party 3 u).host ⟨List.ofFn u, 0⟩ none).2.1 U
  obtain ⟨gg, mild, -⟩ := J.reply0 k X ch ⟨E.kem⟩ T.well.bare (unframe y).1 (unframe y).2 _ _ none hH' one
  have RL := reply_link k X ch s.1.1 (s.1.2.2, s.2) ⟨List.ofFn u, 0⟩ hl (unframe y).1 (unframe y).2
  have lt : c < (replyAt k X ch u s c y).2.1.1.links.length := by
    rw [show (replyAt k X ch u s c y).2.1.1.links.length = _ from (wire_reply_keeps k X ch T.well.bare c _ _ _).1]
    exact (List.getElem?_eq_some_iff.1 hl).1
  have h0 : p.H.l.n = 2 → p.H.l.attempts = 0 := fun v => by
    by_contra z; have := (LT.late (hS.attempts ▸ z)).1; rw [hS.n] at this; omega
  have split := take_spent_at X k.K p.H (unframe y).1 (unframe y).2 h0 gg (lineOf k w e.party 3 u)
  rw [← mild.1] at split
  have kt : Keying r.task ↔ p.H.l.task.attempts = 0 := by
    rw [p2, ← hS.t]; exact ⟨LT.task.keying, fun v => by_contra fun z => (LT.task.batch z).1 v⟩
  have idl : 1 ≤ l.n → idBy X r y = l.sid := fun v => by unfold idBy; rw [p3, LT.id v]; rfl
  -- the relay's test of the audit's draw is the session's
  have sv : servedBy X r (idBy X r y) y = false ↔ p.H.l.n = 2 ∧ p.H.l.task.attempts ≠ 0 ∧
      ¬ Served (X.gOf "audit" [p.H.l.sid, (unframe y).1.drop ((unframe y).1.length - 64)]) p.H.l.task.audits p.H.l.task.candidates 0 := by
    unfold servedBy
    have call (z) : X.call (.g (label "audit") z) = X.fn (.g (label "audit") z) := Msg.call_g X _ (by decide)
    have cond : (r.replies = 2 ∧ ¬ r.online ∧ ¬ Keying r.task) ↔ p.H.l.n = 2 ∧ p.H.l.task.attempts ≠ 0 := by
      rw [kt, ← hS.n]
      refine ⟨fun ⟨a, b, d⟩ => ⟨by have := LT.replies (by simpa using b); omega, d⟩, fun ⟨a, d⟩ => ?_⟩
      have b : r.online = false := by
        by_contra z; have := (LT.late (LT.online.1 (by simpa using z))).1; omega
      exact ⟨by have := LT.replies b; omega, by simp [b], d⟩
    dsimp only
    split_ifs with v
    all_goals try exact ⟨nofun, fun z => absurd (cond.2 ⟨z.1, z.2.1⟩) v⟩
    all_goals
      rename_i v'
      obtain ⟨a, b⟩ := cond.1 v
      obtain ⟨d1, d2, -⟩ := (LT.task.batch (p2 ▸ v.2.2)).2 (by rw [hS.n]; omega)
      rw [← p2] at d1 d2
      simp only [v', if_true, if_false] at d1
      rw [idl (by rw [hS.n]; omega), hS.rid, decide_eq_false_iff_not, Task.candidates, ← hS.t, d1, d2]
      exact ⟨fun z => ⟨a, by rw [← d2, hS.t]; exact b, z⟩, fun z => z.2.2⟩
  change Agree k shown c _ _ (replyAt k X ch u s c y) (next X _ (lineOf k w e.party 3 u)) at AG
  change Unkept c (joined (replyAt k X ch u s c y).2.1) ∨ (∃ L, next X _ (lineOf k w e.party 3 u) = _) ∨ ∃ v H L, next X _ (lineOf k w e.party 3 u) = _ ∧ _ at BK
  have plain (v : Keying r.task) : Plainly shown (next X (p.prog (some (unframe y))) (lineOf k w e.party 3 u)) :=
    J.keying k X ch ⟨E.kem⟩ T.well.bare _ _ _ _ none hH' one (kt.1 v) (by_contra fun z => (LT.late (hS.attempts ▸ z)).2 (p2 ▸ v))
  have unserved (v : servedBy X r (idBy X r y) y = false) : ∃ h L, next X (p.prog (some (unframe y))) (lineOf k w e.party 3 u) = .done (.error h) L ∧
      (h = .spent ∧ (∃ m, (replyAt k X ch u s c y).1 = some m ∧ m.length ≠ 1) ∨ Mute h ∨ h = .failed .inconsistent ∨ h = .blame ∧ ∃ b, L.left = some (some [b])) := by
    obtain ⟨a, b, d⟩ := sv.1 v
    by_cases z : SpentAt X p.H (unframe y).1 (unframe y).2
    · refine ⟨_, _, split.trans (if_pos z), .inl ⟨rfl, J.spent k X ch ⟨E.kem⟩ T.well.bare _ _ _ _ hH' one z (h0 a) ?_⟩⟩
      have nk : ¬ Keying e.task := p2 ▸ fun q => b (kt.1 q)
      exact hS.party ▸ hS.t ▸ (Finset.mem_sort _).2 (LT.old nk)
    · obtain ⟨h, L, q, q'⟩ := unserved_halts X (unframe y).1 (unframe y).2 (K := k.K) a b d z gg (lineOf k w e.party 3 u)
      exact ⟨h, L, split.trans ((if_neg z).trans q), .inr q'⟩
  have kinds {h L} (q : next X (p.prog (some (unframe y))) (lineOf k w e.party 3 u) = .done (.error h) L) :
      h = .spent ∧ servedBy X r (idBy X r y) y = false ∨ Mute h ∨ (∃ w, h = .failed w) ∨ h = .falseTag ∧ Keying r.task ∨ h = .blame ∧ ¬ Keying r.task := by
    rw [kt]
    by_cases z : SpentAt X p.H (unframe y).1 (unframe y).2
    · cases q.symm.trans (split.trans (if_pos z)); exact .inl ⟨rfl, sv.2 ⟨z.1, z.2.1, z.2.2.1⟩⟩
    · exact .inr (take0_kinds k.K p.H _ _ (fun y H L v => (mild.2 y H L v).2) (((if_neg z).symm.trans split.symm).trans q))
  -- a reply that the session takes is shown as it is
  have passes {m : Bytes} (a : (replyAt k X ch u s c y).1 = some m) (b : Keying r.task → m.length ≠ 1) (d : servedBy X r (idBy X r y) y = true) :
      relayShows r (servedBy X r (idBy X r y) y) (replyAt k X ch u s c y).1 = some m ∧
      seenBy X r y (replyAt k X ch u s c y).1 = { r with replies := r.replies + 1, id := idBy X r y, dropped := false } ∧
      ∃ l', (replyAt k X ch u s c y).2.1.1.links[c]? = some l' ∧ (2 ≤ l.n → 3 ≤ l'.n) ∧ ∀ w' e', (∀ l, TaskTie w s e' l → TaskTie w' (joined (replyAt k X ch u s c y).2.1) e' l) →
        e'.party = e.party → e'.task = e.task → e'.base = e.base → e'.id = some (idBy X r y) →
        LinkTie w' (joined (replyAt k X ch u s c y).2.1) e' { r with replies := r.replies + 1, id := idBy X r y, dropped := false } l' := by
    have o : relayShows r (servedBy X r (idBy X r y) y) (replyAt k X ch u s c y).1 = some m := by
      unfold relayShows; rw [a, d, if_neg fun z => b z.1 (by simpa using z.2), if_neg (by simp)]
    refine ⟨o, by unfold seenBy; dsimp only; rw [o, d]; rfl, _, List.getElem?_eq_getElem lt, ?_⟩
    obtain ⟨a1, a2, a3, x, a4, a5, a6⟩ := RL (by rw [show (wireAt k X ch _ _ _ _).1 = some m from a]; nofun) _ (List.getElem?_eq_getElem lt)
    refine ⟨fun v => by omega, fun w' e' gr q1 q2 q3 q4 => ⟨a1.trans (LT.party.trans q1.symm),
      gr _ (LT.task.move q1 q2 q3 a2 (a6.imp_right fun v => ⟨v.1, v.2.1, v.2.2.1⟩)), fun v => by omega, fun _ => q4.trans (congrArg some ?_),
      a3 ▸ LT.online, fun v => ?_, fun v => ⟨by have := (LT.late (a3 ▸ v)).1; omega, q2 ▸ (LT.late (a3 ▸ v)).2⟩, ?_⟩⟩
    · rw [a5]; unfold ridOf
      split
      · rename_i v
        have z : l.attempts = 0 := by by_contra z; have := (LT.late z).1; omega
        unfold idBy sessionInput
        rw [p3, LT.first v, p2, LT.task.1, first_nonces' a4 v z (parties_nodup ok)]; rfl
      · exact idl (by omega)
    · have := LT.replies v
      show _ = r.replies + 1 ∨ _ ∧ 3 ≤ r.replies + 1
      rcases a6 with a6 | a6
      · omega
      · have := (J.passes hl a6.1 a6.2.2.2).1
        omega
    · rw [a1]
      rcases a6 with a6 | a6
      · rw [a6.1]; exact LT.member
      · have m := LT.member
        have z := (J.passes hl a6.1 a6.2.2.2).2
        rw [a6.2.1]
        revert m z; have := a6.1; revert this
        rcases l.task with _ | ⟨S, key, K, _ | kk, ww⟩ | _ <;> try exact fun a => absurd rfl a
        intro _ m z
        simp only [Task.parties, Task.receivers, Finset.union_empty, Finset.mem_sdiff, not_and, not_not] at m z
        exact Finset.mem_union_left _ (z m)
  intro g
  generalize ho : next X (p.prog (some (unframe y))) (lineOf k w e.party 3 u) = o at AG BK plain unserved kinds
  have served (v : ∀ h L, o ≠ .done (.error h) L) : servedBy X r (idBy X r y) y = true := by
    by_contra z
    obtain ⟨h, L, q, -⟩ := unserved (by simpa using z)
    exact v h L q
  rcases o with ⟨h | ⟨v, H⟩, L⟩ | ⟨m, f, L⟩
  · have shut (v : h ≠ .spent) : ShutAt c g.2.1.1 ∧ Unkept c (joined g.2.1) :=
      ⟨AG.2 v, BK.resolve_right fun z => z.elim (fun ⟨_, z⟩ => by cases z; exact v rfl) fun ⟨_, _, _, z, _⟩ => nomatch z⟩
    have sh := AG.1
    rcases kinds rfl with ⟨rfl, sv'⟩ | (rfl | rfl) | ⟨_, rfl⟩ | ⟨rfl, kk⟩ | ⟨rfl, kk⟩
    · obtain ⟨_, _, q, ⟨-, m, a, b⟩ | (z | z) | z | ⟨z, -⟩⟩ := unserved sv' <;> cases q <;> try cases z
      have o : relayShows r (servedBy X r (idBy X r y) y) g.1 = some [] := by
        unfold relayShows; rw [show g.1 = some m from a, sv', if_neg fun z => b (by simpa using z.2), if_pos (by simpa using b)]; rfl
      exact ⟨by rintro _ rfl; exact o.symm, .inl (by unfold seenBy; dsimp only; rw [o, sv']; rfl)⟩
    · exact ⟨by rintro _ rfl; unfold relayShows; rw [show g.1 = none from sh]; simp [heard], .inr (shut nofun)⟩
    · exact ⟨by rintro _ rfl; unfold relayShows; rw [show g.1 = none from sh]; simp [heard], .inr (shut nofun)⟩
    · refine ⟨fun a z => ?_, .inr (shut nofun)⟩
      unfold relayShows; rw [show g.1 = some [] from sh]
      rename_i why
      cases why <;> cases z <;> simp [heard]
    · obtain ⟨b, sh⟩ := sh
      exact ⟨by rintro _ rfl; unfold relayShows; rw [show g.1 = some [b] from sh]; simp [heard, kk], .inr (shut nofun)⟩
    · obtain ⟨m, a, b⟩ := sh
      refine ⟨?_, .inr (shut nofun)⟩
      rintro _ ⟨i, rfl, z⟩
      cases a.symm.trans z
      unfold relayShows; rw [show g.1 = some [byte i] from b]; simp [heard, kk]
  · obtain ⟨o1, o2, l', o3, o4, o5⟩ := passes AG.1 plain (served nofun)
    refine ⟨o1, by rw [o2], AG.2.2, fun z => BK.resolve_right fun q => q.elim (fun ⟨_, q⟩ => nomatch q) fun ⟨a, _, _, q, q'⟩ => by
      cases q; exact q' (z a rfl), fun a keep pool z z' => ?_⟩
    have En := AG.2.1 a keep pool z z'
    refine ⟨En, l', o3, o4 ?_, o2 ▸ o5⟩
    · rcases hat : l.runBelow with i | i
      · obtain ⟨l₁, i₁, a₁, q1, -, -, q2, q3, -, -, -, q4, -⟩ := En
        exact nomatch (Cored.early_unkept hl hat _ _ _ l₁ i₁ a₁ q1 q2 q3).symm.trans q4
      · exact (J.late' hl hat).1
  · obtain ⟨o1, o2, l', o3, -, o5⟩ := passes AG.1 plain (served nofun)
    obtain ⟨-, p', rfl, J', -⟩ := AG
    exact ⟨o1, fun w' e' a1 a2 a3 a4 a5 => ⟨by rw [o2], p', l', rfl, E.kem ▸ J', BK.resolve_right fun q => q.elim (fun ⟨_, q⟩ => nomatch q)
      fun ⟨_, _, _, q, _⟩ => (nomatch q), o3, o2 ▸ o5 w' e' a1 a2 a3 a4 a5⟩⟩
end Refine.Moulin
