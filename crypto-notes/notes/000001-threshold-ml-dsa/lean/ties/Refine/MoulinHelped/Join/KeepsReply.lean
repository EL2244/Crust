import Refine.MoulinHelped.Join.KeepsStep
import Refine.MoulinHelped.Join.KeepsWin
/-! # A reply keeps the tie -/
noncomputable section
namespace Refine.Helped
open Rust hiding le
open Classical Finset Shared.Games Moulin.Proof Common Aeneas.Std moulin_majority
variable {G : MoulinHelped.Setup} {k : MoulinHelped.Kit G} {X : Tables} {Ready : moulin_helped.deposit.Ready → Here G → MoulinHelped.OutputShares → MoulinHelped.ReadyBatch → Prop}
  {Signs : Phases G} {M n : ℕ} {w : World G} {t : Count × List (Seen G)}
  {s : OnState G} {ch : Pick} {u : Fin 2 → Fin 64 → Fin 256}

variable {c : ℕ} {e : Session G} {r : Seen G} {y : Bytes} {δ σ τ : Type} {ready : δ → Option (MoulinHelped.OutputShares × MoulinHelped.ReadyBatch × Bytes)}

theorem forall₂_lookup {α β : Type} {R : α → β → Prop} {l l'} (h : List.Forall₂ R l l') {a} (m : a ∈ l) : ∃ b ∈ l', R a b := by
  induction h with
  | nil => cases m
  | cons h _ ih => exact (List.mem_cons.1 m).elim (fun v => ⟨_, List.mem_cons_self, v ▸ h⟩) fun v => let ⟨b, x, y⟩ := ih v; ⟨b, List.mem_cons_of_mem _ x, y⟩
theorem List.modify_eq_set_getElem?' {l : List (Session G)} {c : ℕ} {x : Session G} {i} (h : l[c]? = some x) (e : some i = x.id) :
    l.modify c ({ · with id := some i }) = l := by
  refine List.ext_getElem? fun j => ?_
  by_cases v : c = j
  · subst v; rw [List.getElem?_modify_eq, h, e]; rfl
  · rw [List.getElem?_modify_ne _ _ v]
/-- The world after a reply that shows out, where the call left w₁. -/
def named (w₁ : World G) (c : ℕ) (id : Bytes) (out : Option Bytes) : World G :=
  if out.isSome then { w₁ with sessions := w₁.sessions.modify c ({ · with id := some id }) } else w₁
def renamed (e : Session G) (st : Stands) (id : Bytes) (out : Option Bytes) : Session G :=
  { e with stands := st, id := if out.isSome then some id else e.id }
theorem named_put (he : w.sessions[c]? = some e) {w₁ : World G} {st : Stands} (h : w₁.sessions = w.sessions.set c { e with stands := st }) (id out) :
    (named w₁ c id out).sessions = w.sessions.set c (renamed e st id out) ∧ (named w₁ c id out).seeds = w₁.seeds ∧
      (named w₁ c id out).committees = w₁.committees ∧ (named w₁ c id out).signed = w₁.signed ∧ (named w₁ c id out).count = w₁.count ∧
      (named w₁ c id out).broke = w₁.broke ∧ (named w₁ c id out).shares = w₁.shares ∧ (named w₁ c id out).reported = w₁.reported := by
  unfold named renamed
  split
  · refine ⟨?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    show w₁.sessions.modify c _ = _
    rw [h]
    refine List.ext_getElem? fun i => ?_
    by_cases v : c = i
    · subst v; rw [List.getElem?_modify_eq, List.getElem?_set_self', List.getElem?_set_self', he]; rfl
    · rw [List.getElem?_modify_ne _ _ v, List.getElem?_set_ne v, List.getElem?_set_ne v]
  · exact ⟨h, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem seen_fields (X : Tables) (r : Seen G) (y m) : (seenBy X r y m).party = r.party ∧ (seenBy X r y m).task = r.task ∧ ((seenBy X r y m).online = r.online ∧
    (seenBy X r y m).request = r.request ∧ (seenBy X r y m).root = r.root) ∧
    (seenBy X r y m).id = if (relayShows r (servedBy X r (idBy X r y) y) m).isSome then some (idBy X r y) else r.id := by
  unfold seenBy; dsimp only; split <;> exact ⟨rfl, rfl, ⟨rfl, rfl, rfl⟩, rfl⟩

/-- The tie after a reply that the relay passes on, from the state in which the call leaves session c. -/
theorem Tied.answer (T : Tied k X Ready Signs n w t s) (he : w.sessions[c]? = some e) (hr : t.2[c]? = some r) (nr : ∀ b, e.stands ≠ .ready b)
    (fresh : e.id = none → ∀ x ∈ w.sessions, x.party = e.party → x.id ≠ some (idBy X r y)) {w₁ : World G} {st : Stands} {out : Option Bytes} {r' : Seen G}
    (ho : r'.party = r.party ∧ r'.task = r.task ∧ (r'.online = r.online ∧ r'.request = r.request ∧ r'.root = r.root) ∧
      r'.id = if out.isSome then some (idBy X r y) else r.id)
    (hw : w₁.seeds = w.seeds ∧ w₁.committees = w.committees ∧ w₁.signed = w.signed ∧ w₁.count = w.count ∧ w₁.broke = w.broke ∧
      w₁.sessions = w.sessions.set c { e with stands := st }) (mk : st.Making → e.stands.Making) {s' : OnState G} (hs : s' = joined (replyAt k X ch u s c y).2.1)
    (side : Sided t.2 c s s') (P : Placed c { e with stands := st } r') (rd : ∀ b, st = .ready b → e.stands.Making ∧ e.id ≠ none)
    (recs : w₁.shares = w.shares ∧ s'.1.1.stored = s.1.1.stored ∧ s'.1.2.2.2.stored = s.1.2.2.2.stored ∨ ∃ z a v, w₁.shares = z :: w.shares ∧
      s'.1.1.stored = a :: s.1.1.stored ∧ s'.1.2.2.2.stored = v :: s.1.2.2.2.stored ∧ (∀ v' ∈ s.1.2.2.2.stored, v.1 = v'.1 → v.2.1 ≠ v'.2.1) ∧
      ∀ w', w'.sessions = w.sessions.set c (renamed e st (idBy X r y) out) → Grown Ready Signs t.2 (some c) w s w' s' → Stores X w' s' z a v)
    (reported : ∀ i ∈ w₁.reported, i ∈ w.reported ∨ ∃ v ∈ s'.1.2.2.2.stored.reverse[i]?, (v.1, v.2.1) ∈ s'.1.2.2.2.reports)
    (stand : ∀ w', w'.signed = w.signed → Grown Ready Signs t.2 (some c) w s w' s' → StandTie k X w' s' Ready Signs c (renamed e st (idBy X r y) out) r') :
    Tied k X Ready Signs (n + 1) (named w₁ c (idBy X r y) out) (t.1, t.2.set c r') s' := by
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hw
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩ := named_put he a6 (idBy X r y) out
  obtain ⟨-, -, p3, -⟩ := T.sessions c e r he hr
  obtain ⟨f1, f2, f3, f4⟩ := ho
  refine T.replied he hr nr hs ⟨b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4, b5.trans a5, b0⟩ ⟨rfl, rfl⟩ ⟨f1, f2, by rw [f4, p3]; rfl⟩ ?_ mk side P ⟨f3.1, f3.2.1⟩ rd
    (recs.imp (b6 ▸ id) fun ⟨z, a, v, q1, q2, q3, q4, q5⟩ => ⟨z, a, v, b6.trans q1, q2, q3, q4, q5 _ b0⟩) (b7 ▸ reported) (stand _ (b3.trans a3))
  unfold renamed
  dsimp only
  split
  · rcases v : e.id with _ | i
    · exact .inr ⟨rfl, _, rfl, fresh v⟩
    · exact .inl (by unfold idBy; rw [p3, v]; rfl)
  · exact .inl rfl

/-- A share that a session stores on this reply stands in the game's records. -/
theorem stored_row (E : Env k X Ready Signs M) (T : Tied k X Ready Signs n w t s) (he : w.sessions[c]? = some e) (mk : e.stands.Making)
    {p : Paused G (Last δ)} {l : MoulinHelped.Link G} (J : Joined k.K ready s c p) (hl : s.1.1.links[c]? = some l) (LT : LinkTie w s e r l) {s' : OnState G}
    {o : Outcome G (Last δ)} {x : Stored} (F : Filed s s' c p o) (hx : o.line.stored = some x) {sh : committee.Share} {data cm}
    (hc : (G.committee e.party, data, cm) ∈ w.committees) (hsh : ∀ key : MoulinHelped.KeyInfo, key.committee = G.committee e.party → key.rho = x.rho → key.t = x.T → ShareIs X sh e.party key data x)
    {id : Bytes} (hid : e.id = some id) {st : Stands} (nm : ¬ st.Making) (out) :
    ∃ a v, s'.1.1.stored = a :: s.1.1.stored ∧ s'.1.2.2.2.stored = v :: s.1.2.2.2.stored ∧ (∀ v' ∈ s.1.2.2.2.stored, v.1 = v'.1 → v.2.1 ≠ v'.2.1) ∧
      v.1 = e.party ∧ Reporting c s' v.2.1 ∧ ∀ w', w'.sessions = w.sessions.set c (renamed e st id out) → Grown Ready Signs t.2 (some c) w s w' s' →
        Stores X w' s' ⟨e.party, sh, e.base.elim id (·.origin), e.base.elim w.shares.length (·.root), id⟩ a v := by
  unfold Filed at F
  rw [hx] at F
  obtain ⟨key, l₀, i, a, h₀, hat, ha, r1, r2, k1, k2, k3, k4, ⟨s1, -, s3, s4⟩, rep, -, k5, k6⟩ := F
  cases hl.symm.trans h₀
  obtain ⟨l₁, h₁, hS, -, ok⟩ := J.link
  obtain ⟨hSn, hSt, hSr, hStr⟩ : l₁.n = p.H.l.n ∧ l₁.task = p.H.l.task ∧ l₁.sid = p.H.l.sid ∧ l₁.attempts = p.H.l.attempts := ⟨hS.n, hS.t, hS.rid, hS.attempts⟩
  cases hl.symm.trans h₁
  obtain ⟨n2, keep, LI⟩ := J.late hl hat ha (by rw [hSt]; revert k3; cases p.H.l.task <;> first | exact fun _ => rfl | nofun)
  have sH : p.H.l.party = e.party := hS.party.symm.trans LT.party
  obtain rfl : id = l.sid := Option.some.inj (hid.symm.trans (LT.id (by omega)))
  obtain ⟨-, I, hI, i1, i2⟩ := (T.well.sound.late a (List.mem_of_getElem? ha)).1
  have sid : List.ofFn I.1.2.2 = l.sid := by rw [i1, LI.rid.1, hSr]; exact ofFn_fix _ _ LI.rid.2.1
  have mem := List.mem_of_getElem? he
  have tt := LT.task.2
  have home : key.committee = G.committee e.party := by
    revert tt; rcases e.base with _ | z
    · rintro ⟨v, -⟩; rw [← hSt, v] at k3; exact (Option.some.inj k3).symm
    · rintro ⟨key₀, -, ⟨S, ρ, v, -⟩ | ⟨S, K, v, -⟩⟩
      · rw [← hSt, v] at k3; cases k3
        exact (Finset.mem_filter.1 (sH ▸ s4 S key₀ _ (hSt ▸ v))).2.symm
      · rcases v with v | v <;> [rw [← hSt, v] at k3; rw [← hSt, v.1] at k3] <;> [skip; rcases K with ⟨_, _ | _, _, _⟩] <;> cases k3
  rw [sH] at r1 r2
  refine ⟨_, _, r2, r1, fun v' hv' q1 q2 => ?_, rfl, rep, fun w' hw g => ⟨⟨rfl, rfl, rfl, (T.sessions c e _ he (List.getElem?_eq_getElem
    (T.seen ▸ (List.getElem?_eq_some_iff.1 he).1))).2.2.2.1⟩, ⟨data, cm, x, g.committees (home ▸ hc), hsh key home k1 k2, rfl, rfl, fun j hj => ?_⟩, ?_, ?_, ?_,
    I, by dsimp only; rw [s1]; exact prefix_at g.passed hI, sid⟩⟩
  · obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hv'
    obtain ⟨z, b, -, m⟩ := T.of_rec hj
    obtain ⟨I', hI', -, no⟩ := (T.stores _ m).made
    dsimp only at hI' no q1 q2
    rw [← q2, s1] at hI'
    cases Option.some.inj (hI.symm.trans hI')
    exact no e mem (q1.trans (T.stores _ m).party.2.1) (sid ▸ hid) mk
  · dsimp only at hj ⊢
    obtain ⟨ne, hj⟩ := Finset.mem_erase.1 hj
    have inn : j ∈ p.H.l.task.partyList ++ p.H.l.task.receiverList := by
      rw [List.mem_append, MoulinHelped.Task.partyList, MoulinHelped.Task.receiverList, Finset.mem_sort, Finset.mem_sort]
      revert k3; rcases p.H.l.task with _ | _ | _ <;> intro k3 <;> cases k3
      exacts [.inl hj, .inr hj]
    obtain ⟨a1, a2⟩ := k6 j inn (sH ▸ ne)
    refine ⟨(Frame.getD_prefix g.framed.pairs a2 _).trans (a1.trans ?_), a2.trans_le g.framed.pairs.length_le⟩
    have ex : ∃ j' ∈ (G.members (G.committee p.H.l.party)).erase p.H.l.party, G.point j' = G.point j := ⟨j, by rw [sH, ← home]; exact Finset.mem_erase.2 ⟨ne, hj⟩, rfl⟩
    rw [k5, Here.stores, dif_pos ex]
    have := ex.choose_spec
    rw [(E.laid.ok.2 _).1.injOn (Finset.mem_of_mem_erase this.1) (by rw [sH, ← home]; exact hj) this.2]
  · dsimp only
    revert tt; rcases e.base with _ | z
    · rintro ⟨v, -⟩
      refine ⟨I, prefix_at (g.passed.filter _) ?_, sid⟩
      rw [s3 _ (hSt ▸ v)]
      exact filter_place _ _ _ _ hI (i2 (by rw [LI.task, ← hSt, v]))
    · rintro ⟨key₀, ⟨b, v₀, m, rfl⟩, ⟨S, ρ, v, -⟩ | ⟨S, K, v, -⟩⟩
      · rw [(k4 S _ ρ (hSt ▸ v)).1]; exact ((T.stores _ m).grow g).origin
      · rcases v with v | v <;> [rw [← hSt, v] at k3; rw [← hSt, v.1] at k3] <;> [skip; rcases K with ⟨_, _ | _, _, _⟩] <;> cases k3
  · dsimp only
    revert tt; rcases e.base with _ | z
    · intro _
      refine ⟨(e.party, key, x.share), ?_, rfl⟩
      rw [r1, List.reverse_cons, ← T.lengths.2, ← List.length_reverse, Option.mem_def]; exact List.getElem?_concat_length
    · rintro ⟨key₀, ⟨b, v₀, m, rfl⟩, ⟨S, ρ, v, -⟩ | ⟨S, K, v, -⟩⟩
      · rw [(k4 S _ ρ (hSt ▸ v)).1]; exact ((T.stores _ m).grow g).root
      · rcases v with v | v <;> [rw [← hSt, v] at k3; rw [← hSt, v.1] at k3] <;> [skip; rcases K with ⟨_, _ | _, _, _⟩] <;> cases k3
  · refine ⟨I, prefix_at g.passed (s1 ▸ hI), by rw [sid]; exact g.ids e mem _ hid, fun e' he' q1 q2 => ?_⟩
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 he'
    rw [hw] at hj
    by_cases v : c = j
    · subst v; cases set_self he hj; exact nm
    · rw [List.getElem?_set_ne v] at hj
      exact absurd (T.distinct c j e e' he hj mk q1 (q2.trans (sid ▸ hid.symm)) (by rw [hid]; nofun)) (Ne.symm v)

variable (Ready Signs) in
/-- What a reply must give: the same bytes on both sides, and the tie. -/
def Answered (k : MoulinHelped.Kit G) (X : Tables) (n : ℕ) (t : Count × List (Seen G)) (s : OnState G) (ch : Pick) (u : Fin 2 → Fin 64 → Fin 256)
    (c : ℕ) (r : Seen G) (y : Bytes) (z : Option Bytes × World G) : Prop :=
  z.1 = relayShows r (servedBy X r (idBy X r y) y) (replyAt k X ch u s c y).1 ∧ Tied k X Ready Signs (n + 1) (named z.2 c (idBy X r y) z.1)
    (t.1, if r.online then r.answered c (unframe y).1 (replyAt k X ch u s c y).1 t.2 else t.2.set c (seenBy X r y (replyAt k X ch u s c y).1))
    (joined (replyAt k X ch u s c y).2.1)
omit k X Ready Signs in
theorem Placed.of {st : Stands} {r' : Seen G} (off : r.online = false) (rt : (∀ b x, st ≠ .signs b x) ∧ (∀ b x, st ≠ .briefs b x) ∧ (st ≠ .ended → r.root = c))
    (h : r'.online = r.online ∧ r'.request = r.request ∧ r'.root = r.root) : Placed c { e with stands := st } r' := by
  unfold Placed
  cases st <;> first | exact absurd rfl (rt.1 _ _) | exact absurd rfl (rt.2.1 _ _) | exact fun o => nomatch (h.1.trans off).symm.trans o |
    exact ⟨h.1.trans off, h.2.2.trans (rt.2.2 nofun)⟩
/-- The same for a session that is no online phase. -/
theorem Tied.plain (T : Tied k X Ready Signs n w t s) (he : w.sessions[c]? = some e) (hr : t.2[c]? = some r) (nr : ∀ b, e.stands ≠ .ready b)
    (fresh : e.id = none → ∀ x ∈ w.sessions, x.party = e.party → x.id ≠ some (idBy X r y)) (off : r.online = false) {w₁ : World G} {st : Stands} {out : Option Bytes}
    (ho : out = relayShows r (servedBy X r (idBy X r y) y) (replyAt k X ch u s c y).1)
    (hw : w₁.seeds = w.seeds ∧ w₁.committees = w.committees ∧ w₁.signed = w.signed ∧ w₁.count = w.count ∧ w₁.broke = w.broke ∧
      w₁.sessions = w.sessions.set c { e with stands := st }) (mk : st.Making → e.stands.Making) {s' : OnState G} (hs : s' = joined (replyAt k X ch u s c y).2.1)
    (side : Sided t.2 c s s') (rt : (∀ b x, st ≠ .signs b x) ∧ (∀ b x, st ≠ .briefs b x) ∧ (st ≠ .ended → r.root = c))
    (rd : ∀ b, st = .ready b → e.stands.Making ∧ e.id ≠ none)
    (recs : w₁.shares = w.shares ∧ s'.1.1.stored = s.1.1.stored ∧ s'.1.2.2.2.stored = s.1.2.2.2.stored ∨ ∃ z a v, w₁.shares = z :: w.shares ∧
      s'.1.1.stored = a :: s.1.1.stored ∧ s'.1.2.2.2.stored = v :: s.1.2.2.2.stored ∧ (∀ v' ∈ s.1.2.2.2.stored, v.1 = v'.1 → v.2.1 ≠ v'.2.1) ∧
      ∀ w', w'.sessions = w.sessions.set c (renamed e st (idBy X r y) out) → Grown Ready Signs t.2 (some c) w s w' s' → Stores X w' s' z a v)
    (reported : ∀ i ∈ w₁.reported, i ∈ w.reported ∨ ∃ v ∈ s'.1.2.2.2.stored.reverse[i]?, (v.1, v.2.1) ∈ s'.1.2.2.2.reports)
    (stand : ∀ w', w'.signed = w.signed → Grown Ready Signs t.2 (some c) w s w' s' → StandTie k X w' s' Ready Signs c (renamed e st (idBy X r y) out)
      (seenBy X r y (replyAt k X ch u s c y).1)) : Answered Ready Signs k X n t s ch u c r y (out, w₁) := by
  have f := seen_fields X r y (replyAt k X ch u s c y).1
  refine ⟨ho, ?_⟩
  rw [if_neg (by simp [off]), ← hs]
  exact T.answer he hr nr fresh (ho ▸ f) hw mk hs side (.of off rt f.2.2.1) rd recs reported stand
variable (E : Env k X Ready Signs M) (T : Tied k X Ready Signs n w t s) (he : w.sessions[c]? = some e) (hr : t.2[c]? = some r)
  (short : y.length < 2 ^ 60) (fresh : e.id = none → ∀ x ∈ w.sessions, x.party = e.party → x.id ≠ some (idBy X r y))
  (hH : HostIs k (lineOf k w e.party 3 u).host e.party (s.1.2.2, s.2) ⟨List.ofFn u, 0⟩) (live : r.dropped = false)
include T he hr fresh
/-- A closed link shows nothing, and the call aborts out of turn. -/
theorem answered_shut (nr : ∀ b, e.stands ≠ .ready b) (h : ShutAt c s.1.1) {st : Stands} (mk : st.Making → e.stands.Making) (off : r.online = false)
    (rt : (∀ b x, st ≠ .signs b x) ∧ (∀ b x, st ≠ .briefs b x) ∧ (st ≠ .ended → r.root = c)) (nr' : ∀ b, st ≠ .ready b)
    (stand : ∀ w', Grown Ready Signs t.2 (some c) w s w' s → StandTie k X w' s Ready Signs c { e with stands := st } r) :
    Answered Ready Signs k X n t s ch u c r y (none, w.put c e st) := by
  have q : replyAt k X ch u s c y = (none, (s.1.1, s.1.2.2, s.2), ⟨List.ofFn u, 0⟩) := wire_closed_reply k X ch _ _ _ h _ _
  have o : none = relayShows r (servedBy X r (idBy X r y) y) (replyAt k X ch u s c y).1 := by rw [q]; simp [relayShows]
  refine T.plain (w₁ := w.put c e st) he hr nr fresh off o ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ mk rfl (.same (by rw [q]; rfl)) rt (fun b v => absurd v (nr' b))
    (.inl (by rw [q]; exact ⟨rfl, rfl, rfl⟩)) (fun _ h => .inl h) ?_
  have v : seenBy X r y (replyAt k X ch u s c y).1 = r := by unfold seenBy; dsimp only; rw [← o]; rfl
  rw [v, q]; exact fun w' _ => stand w'
include E short hH live
/-- A round of a session that waits. f is the state after a message or an abort, and done the world after a result. -/
theorem answered_round {At : σ → Stage G (Last δ) → Prop} {keeps ends round kem} (R : Rounds X kem At keeps ends round)
    (hk : ∀ v ∈ kem, w.seeds (k.host e.party) = v) (nr : ∀ b, e.stands ≠ .ready b) {st : σ} {g} (A : At st (.waits g))
    (F : Tracks X w s ready c e r (.waits g)) (f : σ → Stands) (done : σ → τ → World G) (mk : e.stands.Making)
    (off : r.online = false ∧ r.root = c) (fm : ∀ x, (f x).Making)
    (stand : ∀ x q w' s' e' r', Grown Ready Signs t.2 (some c) w s w' s' → At x q → q.Open → e'.party = e.party → e'.task = e.task → e'.base = e.base →
      e'.stands = f x → r'.online = r.online → Tracks X w' s' ready c e' r' q → StandTie k X w' s' Ready Signs c e' r')
    (kept : ∀ x v z g' p l, keeps v z → At x (.confirms g') → Joined k.K ready s c p → s.1.1.links[c]? = some l → LinkTie w s e r l → RootAt s c r.request → ∀ m L,
      Filed s (joined (replyAt k X ch u s c y).2.1) c p (.wait m g' L) → L.stored = some z →
      Replied X ready w s (joined (replyAt k X ch u s c y).2.1) c e (seenBy X r y (replyAt k X ch u s c y).1) (idBy X r y)
        (relayShows r (servedBy X r (idBy X r y) y) (replyAt k X ch u s c y).1) (.wait m g' L) →
      Answered Ready Signs k X n t s ch u c r y (some (m.getD []), done x v))
    (ended : ∀ x v m b H, ends v m b H → At x .ended → m = (shown ready b).getD [] ∧ ((∀ a, b = .done a → ready a = none) ∧ done x v = w.put c e (f x) ∨
      ∃ a keep p z bt, b = .done a ∧ ready a = some (keep, p, z) ∧ done x v = w.put c e (.ready bt) ∧ Ready bt H keep p ∧ ¬ Keying e.task)) :
    Answered Ready Signs k X n t s ch u c r y (w.after (round st (slice y) (arr _ (u 0))) fun
      | (.Ok (.Send m), x) => (some (bytes m.val), w.put c e (f x)) | (.Ok (.Done v m), x) => (some (bytes m.val), done x v)
      | (.Err a, x) => (heard a, w.put c e (f x))) := by
  obtain ⟨-, p, l, rfl, J, U, hl, LT, RA⟩ := F
  rw [E.kem] at J
  have RF := reply_shown (ch := ch) (y := y) E T he hr live J U hl LT RA hH
  have SD := (reply_sided (ch := ch) (u := u) (y := y) T he hr J hl LT RA).1
  have rt (x) : (∀ b z, f x ≠ .signs b z) ∧ (∀ b z, f x ≠ .briefs b z) ∧ (f x ≠ .ended → r.root = c) :=
    ⟨fun _ _ v => (v ▸ fm x :), fun _ _ v => (v ▸ fm x :), fun _ => off.2⟩
  have rd (x b) (v : f x = .ready b) : e.stands.Making ∧ e.id ≠ none := (v ▸ fm x : (Stands.ready b).Making).elim
  have FL := (J.booked k X ch T.well.bare (unframe y).1 (unframe y).2 (lineOf k w e.party 3 u).host ⟨List.ofFn u, 0⟩ none).1
  obtain ⟨⟨v, x⟩, hv, ev⟩ := w.after_spec (R.waits st _ (slice y) (arr _ (u 0)) (lineOf k w e.party 3 u) A ⟨rfl, rfl, hk, rfl, fun i hi => by
    obtain rfl : i = 0 := by simpa using hi
    exact (fixed_arr 64#usize (u 0)).symm⟩) fun
      | (.Ok (.Send m), x) => (some (bytes m.val), w.put c e (f x)) | (.Ok (.Done v m), x) => (some (bytes m.val), done x v)
      | (.Err a, x) => (heard a, w.put c e (f x))
  rw [ev, bytes_of_slice E.bits short] at *
  change Filed s _ c p (next X (p.prog (some (unframe y))) (lineOf k w e.party 3 u)) at FL
  dsimp only at RF
  generalize next X (p.prog (some (unframe y))) (lineOf k w e.party 3 u) = o at RF FL hv
  have on := (seen_fields X r y (replyAt k X ch u s c y).1).2.2.1.1
  have same (h : o.line.stored = none) : (joined (replyAt k X ch u s c y).2.1).1.1.stored = s.1.1.stored ∧
      (joined (replyAt k X ch u s c y).2.1).1.2.2.2.stored = s.1.2.2.2.stored := by unfold Filed at FL; rw [h] at FL; exact FL.symm
  rcases o with ⟨h | ⟨b, H⟩, L⟩ | ⟨m, g', L⟩
  · obtain ⟨a, rfl, nm, A', z⟩ := hv
    exact T.plain (w₁ := w.put c e (f x)) he hr nr fresh off.1 (RF.1 a nm) ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ (fun _ => mk) rfl SD (rt x) (rd x) (.inl ⟨rfl, same z⟩) (fun _ h => .inl h)
      fun w' _ gr => stand x .ended w' _ _ _ gr A' trivial rfl rfl rfl rfl on RF.2
  · obtain ⟨v, m, rfl, en, A', z⟩ := hv
    obtain ⟨o1, o2, o3, o4, o5⟩ := RF
    obtain ⟨q, ⟨q1, q2⟩ | ⟨a, keep, pool, zz, bt, q1, q2, q3, q4, q5⟩⟩ := ended x v _ b H en A'
    · have o := (congrArg some q).trans o1.symm
      show Answered _ _ _ _ _ _ _ _ _ _ _ _ (_, done x v)
      rw [q2]
      exact T.plain (w₁ := w.put c e (f x)) he hr nr fresh off.1 o ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ (fun _ => mk) rfl SD (rt x) (rd x) (.inl ⟨rfl, same z⟩) (fun _ h => .inl h)
        fun w' _ gr => stand x .ended w' _ _ _ gr A' trivial rfl rfl rfl rfl on (.inr ⟨o3, o4 q1⟩)
    · have o := (congrArg some q).trans o1.symm
      show Answered _ _ _ _ _ _ _ _ _ _ _ _ (_, done x v)
      rw [q3]
      obtain ⟨En, l', a1, a2, a3, a4⟩ := o5 a keep pool zz q1 q2
      have hid : e.id = some (idBy X r y) := by
        have := LT.id (a3 l hl)
        unfold idBy; rw [(T.sessions c e r he hr).2.2.1, this]; rfl
      refine T.plain (w₁ := w.put c e (.ready bt)) he hr nr fresh off.1 o ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ nofun rfl SD ⟨nofun, nofun, fun _ => off.2⟩
        (fun _ _ => ⟨mk, by rw [hid]; nofun⟩) (.inl ⟨rfl, same z⟩) (fun _ h => .inl h) fun w' sg gr => ?_
      have L' := a4 w' (renamed e (.ready bt) (idBy X r y) (some (bytes m.val))) (fun _ h => h.grow gr) rfl rfl rfl rfl
      refine ⟨q5, nofun, .inr ⟨o2, H, keep, pool, l', q4, En, o3, a1, L', L'.party ▸ L'.old q5, a2, fun x hx v1 v2 => ?_⟩⟩
      obtain ⟨z, -, st⟩ := forall₂_lookup T.started (show x ∈ w.signed from sg ▸ hx)
      exact absurd mk (st.2.2.2.1.2 e (List.mem_of_getElem? he) v1.symm (hid.trans v2))
  · unfold Steps at hv
    rcases z : L.stored with _ | z' <;> simp only [z] at hv
    · obtain ⟨v, rfl, bm, A'⟩ := hv
      have o := (congrArg some bm).trans RF.1.symm
      exact T.plain (w₁ := w.put c e (f x)) he hr nr fresh off.1 o ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ (fun _ => mk) rfl SD (rt x) (rd x) (.inl ⟨rfl, same z⟩) (fun _ h => .inl h)
        fun w' _ gr => stand x (.waits g') w' _ _ _ gr A' trivial rfl rfl rfl rfl on (RF.2 w' _ (fun _ h => h.grow gr) rfl rfl rfl rfl)
    · obtain ⟨v', v, rfl, bm, kp, A'⟩ := hv
      show Answered _ _ _ _ _ _ _ _ _ _ _ _ (some (bytes v.val), done x v')
      rw [bm]
      exact kept x v' z' g' p l kp A' J hl LT RA m L FL z RF
/-- The last echo on a stored share. -/
theorem answered_confirm {At : σ → Stage G (Last Unit) → Prop} {confirm} (C : Confirming X (w.seeds (k.host e.party)) At confirm)
    (nr : ∀ b, e.stands ≠ .ready b) {st : σ} {g i} (A : At st (.confirms g)) (F : Tracks X w s (fun _ => none) c e r (.confirms g))
    {v} (hv : v ∈ s.1.2.2.2.stored.reverse[i]?) (hp : v.1 = e.party) (rep : Reporting c s v.2.1) (off : r.online = false) :
    Answered Ready Signs k X n t s ch u c r y (w.after (confirm st (slice y)) fun
      | .Ok _ => (some [], { w.put c e .ended with reported := i :: w.reported }) | .Err a => (heard a, w.put c e .ended)) := by
  obtain ⟨-, p, l, rfl, J, U, hl, LT, RA⟩ := F
  rw [E.kem] at J
  have RF := reply_shown (ch := ch) (y := y) E T he hr live J U hl LT RA hH
  have SD := (reply_sided (ch := ch) (u := u) (y := y) T he hr J hl LT RA).1
  obtain ⟨FL, -, RP⟩ := J.booked k X ch T.well.bare (unframe y).1 (unframe y).2 (lineOf k w e.party 3 u).host ⟨List.ofFn u, 0⟩ none
  obtain ⟨x, hx, ev⟩ := w.after_spec (C.due st _ (slice y) (lineOf k w e.party 3 u) A ⟨rfl, rfl, fun _ h => Option.some.inj h, rfl, nofun⟩) fun
      | .Ok _ => (some [], { w.put c e .ended with reported := i :: w.reported }) | .Err a => (heard a, w.put c e .ended)
  rw [ev, bytes_of_slice E.bits short] at *
  change Filed s _ c p (next X (p.prog (some (unframe y))) (lineOf k w e.party 3 u)) at FL
  change ∀ key, _ → (∃ v L, next X (p.prog (some (unframe y))) (lineOf k w e.party 3 u) = _) → _ at RP
  dsimp only at RF
  generalize next X (p.prog (some (unframe y))) (lineOf k w e.party 3 u) = o at RF FL RP hx
  have same (h : o.line.stored = none) : (joined (replyAt k X ch u s c y).2.1).1.1.stored = s.1.1.stored ∧
      (joined (replyAt k X ch u s c y).2.1).1.2.2.2.stored = s.1.2.2.2.stored := by unfold Filed at FL; rw [h] at FL; exact FL.symm
  rcases o with ⟨h | ⟨b, H⟩, L⟩ | ⟨m, g', L⟩
  · obtain ⟨a, rfl, nm, z⟩ := hx
    exact T.plain (w₁ := w.put c e .ended) he hr nr fresh off (RF.1 a nm) ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ nofun rfl SD ⟨nofun, nofun, fun v => absurd rfl v⟩ nofun
      (.inl ⟨rfl, same z⟩) (fun _ h => .inl h) fun _ _ _ => RF.2
  · obtain ⟨rfl, z, rfl⟩ := hx
    obtain ⟨o1, -, o3, o4, -⟩ := RF
    obtain ⟨l₀, h₀, hS, -⟩ := J.link
    obtain ⟨hSn, hSt, hSr, hStr⟩ : l₀.n = p.H.l.n ∧ l₀.task = p.H.l.task ∧ l₀.sid = p.H.l.sid ∧ l₀.attempts = p.H.l.attempts := ⟨hS.n, hS.t, hS.rid, hS.attempts⟩
    cases hl.symm.trans h₀
    refine T.plain (w₁ := { w.put c e .ended with reported := i :: w.reported }) he hr nr fresh off o1.symm ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ nofun rfl SD
      ⟨nofun, nofun, fun v => absurd rfl v⟩ nofun (.inl ⟨rfl, same z⟩) (fun j hj => ?_) fun _ _ _ => .inr ⟨o3, o4 fun _ _ => rfl⟩
    rcases List.mem_cons.1 hj with rfl | hj
    · exact .inr ⟨v, (same z).2 ▸ hv, by rw [hp, ← LT.party, hS.party]; exact RP _ rep ⟨_, _, rfl⟩⟩
    · exact .inl hj
  · exact hx.elim
/-- The case of a store, for key generation and resharing alike. -/
theorem answered_store {At : σ → Stage G (Last Unit) → Prop} {confirm} (C : Confirming X (w.seeds (k.host e.party)) At confirm) (mk : e.stands.Making)
    {sh : committee.Share} {z : Stored} {data cm} (hc : (G.committee e.party, data, cm) ∈ w.committees)
    (hsh : ∀ key : MoulinHelped.KeyInfo, key.committee = G.committee e.party → key.rho = z.rho → key.t = z.T → ShareIs X sh e.party key data z) {x : σ} {g' p l m L}
    (A : At x (.confirms g')) (J : Joined k.K (fun _ : Unit => none) s c p) (hl : s.1.1.links[c]? = some l) (LT : LinkTie w s e r l) (RA : RootAt s c r.request)
    (off : r.online = false ∧ r.root = c) (FL : Filed s (joined (replyAt k X ch u s c y).2.1) c p (.wait m g' L)) (hz : L.stored = some z)
    (RF : Replied X (fun _ : Unit => none) w s (joined (replyAt k X ch u s c y).2.1) c e (seenBy X r y (replyAt k X ch u s c y).1) (idBy X r y)
      (relayShows r (servedBy X r (idBy X r y) y) (replyAt k X ch u s c y).1) (.wait m g' L)) {st : Stands} (nm : ¬ st.Making) (kind : (∀ b x, st ≠ .signs b x) ∧ (∀ b x, st ≠ .briefs b x) ∧ ∀ b, st ≠ .ready b)
    (stand : ∀ w' s' e' r', e'.stands = st → e'.party = e.party → e'.task = e.task → Confirming X (w'.seeds (k.host e'.party)) At confirm →
      (∃ f, At x (.confirms f) ∧ Tracks X w' s' (fun _ => none) c e' r' (.confirms f) ∧
        ∃ v ∈ s'.1.2.2.2.stored.reverse[w.shares.length]?, v.1 = e'.party ∧ Reporting c s' v.2.1) → StandTie k X w' s' Ready Signs c e' r') :
    Answered Ready Signs k X n t s ch u c r y (some (m.getD []), (w.store e (idBy X r y) sh).put c e st) := by
  have FL' := FL
  unfold Filed at FL'
  simp only [Next.line, hz] at FL'
  obtain ⟨-, l₀, i, -, h₀, hat, -⟩ := FL'
  cases hl.symm.trans h₀
  have hid : e.id = some (idBy X r y) := by
    have := LT.id (by have := (J.late' hl hat).1; omega)
    unfold idBy; rw [(T.sessions c e r he hr).2.2.1, this]; rfl
  obtain ⟨a, v, q1, q2, q3, q4, q5, q6⟩ := stored_row E T he mk J hl LT FL hz hc hsh hid nm (some (m.getD []))
  refine T.plain (w₁ := (w.store e (idBy X r y) sh).put c e st) he hr (fun _ h => by rw [h] at mk; exact mk) fresh off.1 RF.1.symm ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ (absurd · nm) rfl
    (reply_sided T he hr J hl LT RA).1 ⟨kind.1, kind.2.1, fun _ => off.2⟩ (fun b v => absurd v (kind.2.2 b))
    (.inr ⟨_, a, v, rfl, q1, q2, q3, q6⟩) (fun _ h => .inl h) fun w' _ gr => stand w' _ _ _ rfl rfl rfl (gr.seeds ▸ C)
      ⟨g', A, RF.2 w' _ (fun _ h => h.grow gr) rfl rfl rfl rfl, v, ?_, q4, q5⟩
  rw [q2, List.reverse_cons, ← T.lengths.2, ← List.length_reverse, Option.mem_def]; exact List.getElem?_concat_length
omit he hr fresh E short hH live in
/-- A failed step of the phase e, which has ended, erases its batch. -/
theorem Tied.erase {b : ℕ} {e₀ : Session G} {bt bt'} (he : w.sessions[c]? = some e) (hr : t.2[c]? = some r) (hb : w.sessions[b]? = some e₀)
    (h₀ : e₀.stands = .ready bt) (er : Signs.erased bt') (en : e.stands = .ended) (on : r.online = true ∧ r.root = b) (nk : ¬ Keying e.task ∧ e.id ≠ none)
    {st : Stands} (hst : (∃ x, st = .signs b x) ∨ ∃ x, st = .briefs b x) :
    Tied k X Ready Signs n ({ w with sessions := w.sessions.set b { e₀ with stands := .ready bt' } }.put c e st)
      (t.1, t.2.map fun x => if x.root = b then { x with dropped := true } else x) s := by
  have cb : c ≠ b := fun v => by subst v; cases he.symm.trans hb; exact nomatch en.symm.trans h₀
  set w' := ({ w with sessions := w.sessions.set b { e₀ with stands := .ready bt' } } : World G).put c e st with hw'
  have at_b : w'.sessions[b]? = some { e₀ with stands := .ready bt' } := by
    simp only [hw', World.put]; rw [List.getElem?_set_ne cb, List.getElem?_set_self (List.getElem?_eq_some_iff.1 hb).1]
  have stay (i : ℕ) (v : i ≠ b) (v' : i ≠ c) : w'.sessions[i]? = w.sessions[i]? := by
    simp only [hw', World.put]; rw [List.getElem?_set_ne (Ne.symm v'), List.getElem?_set_ne (Ne.symm v)]
  have at_c : w'.sessions[c]? = some { e with stands := st } := by
    simp only [hw', World.put]; rw [List.getElem?_set_self (by simpa using (List.getElem?_eq_some_iff.1 he).1)]
  have old (i : ℕ) (x : Session G) (h : w'.sessions[i]? = some x) : ∃ x₀ : Session G, w.sessions[i]? = some x₀ ∧ x₀.party = x.party ∧ x₀.task = x.task ∧ x₀.id = x.id ∧
      (x.stands.Making → x₀ = x) ∧ (i ≠ b → i ≠ c → x₀ = x) ∧ ∀ z, x.stands = .ready z → ∃ z', x₀.stands = .ready z' := by
    by_cases v' : i = c
    · subst v'; cases at_c.symm.trans h
      refine ⟨e, he, rfl, rfl, rfl, fun m => ?_, fun _ v => absurd rfl v, fun z v => ?_⟩ <;> rcases hst with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
        first | exact m.elim | cases v
    by_cases v : i = b
    · subst v; cases at_b.symm.trans h
      exact ⟨e₀, hb, rfl, rfl, rfl, False.elim, fun v => absurd rfl v, fun _ _ => ⟨bt, h₀⟩⟩
    · exact ⟨x, (stay i v v').symm.trans h, rfl, rfl, rfl, fun _ => rfl, fun _ _ => rfl, fun z q => ⟨z, q⟩⟩
  have new (i : ℕ) (x : Session G) (h : w.sessions[i]? = some x) : ∃ x' : Session G, w'.sessions[i]? = some x' ∧ x'.party = x.party ∧ x'.id = x.id := by
    by_cases v' : i = c
    · subst v'; cases he.symm.trans h; exact ⟨_, at_c, rfl, rfl⟩
    by_cases v : i = b
    · subst v; cases hb.symm.trans h; exact ⟨_, at_b, rfl, rfl⟩
    · exact ⟨x, (stay i v v').trans h, rfl, rfl⟩
  have seen (i : ℕ) (x : Seen G) (h : (t.2.map fun x => if x.root = b then { x with dropped := true } else x)[i]? = some x) :
      ∃ x₀ : Seen G, t.2[i]? = some x₀ ∧ (x₀.root = b ∧ x = { x₀ with dropped := true } ∨ x₀.root ≠ b ∧ x = x₀) := by
    rw [List.getElem?_map] at h
    obtain ⟨x₀, a, rfl⟩ := Option.map_eq_some_iff.1 h
    exact ⟨x₀, a, by split; exacts [.inl ⟨‹_›, rfl⟩, .inr ⟨‹_›, rfl⟩]⟩
  have g : Grown' Ready Signs t.2 (some b) none w s w' s := by
    refine ⟨.refl' _ _, T.well.names, rfl, fun _ h => h, fun _ h => h, List.prefix_refl _, ⟨[], rfl, nofun, Nat.zero_le _⟩, fun i x z ne hx hz =>
      ⟨x, (stay i (fun v => ne (congrArg some v.symm)) fun v => ?_).trans hx, z, hz, id, fun _ _ p h => ⟨p, h, rfl, rfl, rfl⟩⟩, fun x hx i hi => ?_, fun x hx m i hi => .inl ?_,
      fun _ _ _ _ _ _ _ _ _ _ _ _ _ => ⟨rfl, rfl⟩, fun _ h => .inl h⟩
    · subst v; cases he.symm.trans hx; exact nomatch en.symm.trans hz
    · obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hx
      obtain ⟨x', a1, a2, a3⟩ := new j x hj
      exact ⟨x', List.mem_of_getElem? a1, a2, a3.trans hi⟩
    · obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hx
      obtain ⟨x₀, a1, -, -, -, a2, -⟩ := old j x hj
      cases a2 m; exact ⟨x, List.mem_of_getElem? a1, rfl, hi, m⟩
  have len : w'.sessions.length = w.sessions.length := by simp [hw', World.put]
  obtain ⟨rb, hrb⟩ : ∃ r, t.2[b]? = some r := ⟨_, List.getElem?_eq_getElem (T.seen ▸ (List.getElem?_eq_some_iff.1 hb).1)⟩
  have Pb := T.extra.placed b e₀ rb hb hrb
  unfold Placed at Pb; rw [h₀] at Pb
  have both (i : ℕ) (x : Session G) (z : Seen G) (hx : w'.sessions[i]? = some x) (hz : (t.2.map fun x => if x.root = b then { x with dropped := true } else x)[i]? = some z) :
      ((i ≠ b ∧ i ≠ c) ∧ w.sessions[i]? = some x ∧ t.2[i]? = some z ∧ z.root ≠ b) ∨ (z.party = x.party ∧ z.task = x.task ∧ z.id = x.id ∧ x.party ∉ G.corrupt ∧
        StandTie k X w' s Ready Signs i x z) ∧ Placed i x z := by
    obtain ⟨x₀, a1, a2, a3, a4, -, a5, -⟩ := old i x hx
    obtain ⟨z₀, b1, ⟨b2, rfl⟩ | ⟨b2, rfl⟩⟩ := seen i z hz
    swap
    · have v : i ≠ b := fun v => by subst v; cases hrb.symm.trans b1; exact b2 Pb.2
      have v' : i ≠ c := fun v => by subst v; cases hr.symm.trans b1; exact b2 on.2
      exact .inl ⟨⟨v, v'⟩, a5 v v' ▸ a1, b1, b2⟩
    obtain ⟨q1, q2, q3, q4, S⟩ := T.sessions i x₀ z₀ a1 b1
    have P := T.extra.placed i x₀ z₀ a1 b1
    suffices h : StandTie k X w' s Ready Signs i x { z₀ with dropped := true } ∧ Placed i x { z₀ with dropped := true } from
      .inr ⟨⟨q1.trans a2, q2.trans a3, q3.trans a4, a2 ▸ q4, h.1⟩, h.2⟩
    unfold StandTie Placed at *
    by_cases v' : i = c
    · subst v'; cases at_c.symm.trans hx; cases hr.symm.trans b1
      rcases hst with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact ⟨⟨nk.1, nk.2, _, at_b, bt', rfl, .inl ⟨rfl, er⟩⟩, on⟩
    by_cases v : i = b
    · subst v; cases at_b.symm.trans hx; cases hb.symm.trans a1; cases hrb.symm.trans b1
      rw [h₀] at S
      exact ⟨⟨S.1, S.2.1, .inl ⟨rfl, er⟩⟩, Pb⟩
    cases a5 v v'
    revert S P
    rcases x.stands with _ | _ | _ | _ | _ | _ | _ | _ | _ <;> dsimp only <;> intro S P <;> try exact absurd (P.2.symm.trans b2) v
    · cases P.2.symm.trans b2; exact ⟨⟨S.1, S.2.1, _, at_b, bt', rfl, .inl ⟨rfl, er⟩⟩, P⟩
    · cases P.2.symm.trans b2; exact ⟨⟨S.1, S.2.1, _, at_b, bt', rfl, .inl ⟨rfl, er⟩⟩, P⟩
    · exact ⟨.inl rfl, fun _ => rfl⟩
  have back (i : ℕ) (z : Seen G) (hz : (t.2.map fun x => if x.root = b then { x with dropped := true } else x)[i]? = some z) :
      ∃ z₀ : Seen G, t.2[i]? = some z₀ ∧ z.party = z₀.party ∧ z.online = z₀.online ∧ z.request = z₀.request := by
    obtain ⟨z₀, b1, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩ := seen i z hz <;> exact ⟨_, b1, rfl, rfl, rfl⟩
  refine T.next' g T.well T.whole T.count T.committees T.once (fun _ h => .inl h) (T.links.trans len.symm) (by simp [T.seen, len])
    (fun i x z hx hz => (both i x z hx hz).imp (fun h => ⟨⟨nofun, h.2.1, h.2.2.1⟩, fun _ v => h.2.2.2 (Option.some.inj v).symm⟩) (·.1))
    (fun i i' x x' hx hx' m p d ne => ?_) T.lengths (fun _ h => .inl h) (T.started.imp fun _ _ h => h.grow g) (fun _ h => .inl h)
    (fun _ h => h) (fun _ h => h) (fun _ h => .inl h) T.runs T.led T.rings T.met
    ⟨fun i x z hx hz => (both i x z hx hz).elim (fun h => T.extra.placed i x z h.2.1 h.2.2.1) (·.2), fun i i' x x' z z' hx hx' q q' p d => ?_,
      fun i i' z z' hz hz' q q' p d => ?_, fun z hz q => ?_, T.extra.marks⟩
  · obtain ⟨x₀, a1, -, -, -, a2, -⟩ := old i x hx
    obtain ⟨x₁, b1, b2, -, b3, -⟩ := old i' x' hx'
    cases a2 m; exact T.distinct i i' x x₁ a1 b1 m (b2.trans p) (b3.trans d) ne
  · obtain ⟨x₀, a1, a2, -, a3, -, -, a4⟩ := old i x hx
    obtain ⟨x₁, b1, b2, -, b3, -, -, b4⟩ := old i' x' hx'
    obtain ⟨_, a4⟩ := a4 z q
    obtain ⟨_, b4⟩ := b4 z' q'
    exact T.extra.sole i i' x₀ x₁ _ _ a1 b1 a4 b4 (b2.trans (p.trans a2.symm)) (b3.trans (d.trans a3.symm))
  · obtain ⟨y₀, a1, a2, a3, a4⟩ := back i z hz
    obtain ⟨y₁, b1, b2, b3, b4⟩ := back i' z' hz'
    exact T.extra.asked i i' y₀ y₁ a1 b1 (a3 ▸ q) (b3 ▸ q') (b2.symm.trans (p.trans a2)) (b4.symm.trans (d.trans a4))
  · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hz
    obtain ⟨y₀, a1, a2, a3, a4⟩ := back i z hi
    rw [a2, a4]; exact T.extra.logged y₀ (List.mem_of_getElem? a1) (a3 ▸ q)
/-- A round of an online phase on the ready batch at place b. -/
theorem answered_online (nr : ∀ b, e.stands ≠ .ready b) {b : ℕ} (P : r.online = true ∧ r.root = b) {At : Here G → MoulinHelped.OutputShares → MoulinHelped.ReadyBatch → σ → Stage G (Last Bool) → Prop}
    {st : σ} (S : PhaseTie X w s Ready Signs At c e r b st) {e₀ : Session G} {bt} (h₀ : w.sessions[b]? = some e₀) (h1 : e₀.stands = .ready bt) (f : σ → Stands)
    (hf : ∀ x, (∃ z, f x = .signs b z) ∨ ∃ z, f x = .briefs b z)
    (stand : ∀ x w' s' e' r', e'.stands = f x → PhaseTie X w' s' Ready Signs At c e' r' b x → StandTie k X w' s' Ready Signs c e' r')
    {round : σ → Slice U8 → Result (core.result.Result (moulin_majority.Step τ) Abort × σ × moulin_helped.deposit.Ready)}
    (R : ∀ H keep p p', Ready bt H keep p' → p'.key = p.key → p'.A = p.A → p'.maskedKey = p.maskedKey →
      (∃ ends, Rounds X none (At H keep p) (fun _ _ => False) ends (fun s y _ => (fun r => (r.1, r.2.1)) <$> round s y) ∧
        ∀ v m z H', ends v m z H' → z = .last m ∨ ∃ a, z = .done a ∧ m = []) ∧
      ∀ s g y, At H keep p s g → WP.spec (round s y) fun r => if Keeps r.1 then r.2.2 = bt else Signs.erased r.2.2) :
    Answered Ready Signs k X n t s ch u c r y (w.after (round st (slice y)) fun (x, s, b') =>
      let w' := { w with sessions := w.sessions.set b { e₀ with stands := .ready b' } }
      match x with
      | .Ok (.Send m) => (some (bytes m.val), w'.put c e (f s)) | .Ok (.Done _ m) => (some (bytes m.val), w'.put c e .ended)
      | .Err a => (heard a, w'.put c e (f s))) := by
  obtain ⟨nk, ni, e₁, h₁, bt₁, h2, ⟨d, -⟩ | ⟨H, keep, p₀, p', g, A, rd, k1, k2, k3, ⟨-, p, l, rfl, J, U, hl, LT, RA⟩, RU⟩⟩ := S
  · exact nomatch live.symm.trans d
  cases h₀.symm.trans h₁; cases h1.symm.trans h2
  rw [E.kem] at J
  obtain ⟨⟨ends, RR, en⟩, kp⟩ := R H keep p₀ p' rd k1 k2 k3
  obtain ⟨⟨v, x, b'⟩, ev, kp⟩ := WP.spec_imp_exists (kp st _ (slice y) A)
  have hv := RR.waits st _ (slice y) (arr _ (u 0)) (lineOf k w e.party 3 u) A ⟨rfl, rfl, nofun, rfl, fun i hi => by
    obtain rfl : i = 0 := by simpa using hi
    exact (fixed_arr 64#usize (u 0)).symm⟩
  rw [ev, show ((fun r => (r.1, r.2.1)) <$> Result.ok (v, x, b') : Result _) = .ok (v, x) by first | exact map_pure _ _ | simp | rfl] at hv
  replace hv := (WP.spec_ok (v, x)).1 hv
  rw [ev, after_ok, bytes_of_slice E.bits short] at *
  have RF := reply_shown (ch := ch) (y := y) E T he hr live J U hl LT RA hH
  have SD := (reply_sided (ch := ch) (u := u) (y := y) T he hr J hl LT RA).1
  have FL := (J.booked k X ch T.well.bare (unframe y).1 (unframe y).2 (lineOf k w e.party 3 u).host ⟨List.ofFn u, 0⟩ none).1
  obtain ⟨p1, p2, p3, -⟩ := T.sessions c e r he hr
  have out (m) : relayShows r (servedBy X r (idBy X r y) y) m = m := by simp [relayShows, servedBy, P.1, p2, nk]
  obtain ⟨i, hi⟩ := Option.ne_none_iff_exists'.1 ni
  have hid : idBy X r y = i := by unfold idBy; rw [p3, hi]; rfl
  have ids (o : Option Bytes) : r.id = if o.isSome then some (idBy X r y) else r.id := by rw [hid, p3, hi, ite_self]
  have calm (m z) : r.calm m z ↔ part r.request 3 = [1] ∨ r.Fits m z := by unfold Seen.calm; split <;> simp [*]
  obtain ⟨left, hleft⟩ : ∃ left, r.rounds - r.replies = left + 1 := by
    rcases h : r.rounds - r.replies with _ | left
    exacts [(h ▸ RU : Runs X _ 0 _ _).elim, ⟨left, rfl⟩]
  rw [hleft] at RU
  replace RU := RU (unframe y) (lineOf k w e.party 3 u)
  have kinds := online_kinds (ch := ch) (y := y) E T J hl LT P.1 hH
  change Filed s _ c p (next X (p.prog (some (unframe y))) (lineOf k w e.party 3 u)) at FL
  dsimp only at RF hv kp
  rw [out] at RF
  unfold Answered
  rw [out, if_pos P.1]
  generalize next X (p.prog (some (unframe y))) (lineOf k w e.party 3 u) = o at RF FL hv RU kinds
  have same (h : o.line.stored = none) : (joined (replyAt k X ch u s c y).2.1).1.1.stored = s.1.1.stored ∧
      (joined (replyAt k X ch u s c y).2.1).1.2.2.2.stored = s.1.2.2.2.stored := by unfold Filed at FL; rw [h] at FL; exact FL.symm
  have kept (h : Keeps v) : ({ w with sessions := w.sessions.set b { e₀ with stands := .ready b' } } : World G) = w := by
    rw [if_pos h] at kp; subst kp; rw [← h1, set_same h₀]
  have closes (o : Option Bytes) (m : ℕ) (z : _ ∧ _) := T.answer (ch := ch) (u := u) (w₁ := w.put c e .ended) (out := o) (r' := { r with replies := m, dropped := true })
    he hr nr fresh ⟨rfl, rfl, ⟨rfl, rfl, rfl⟩, ids o⟩ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ nofun rfl SD (fun _ => rfl) nofun (.inl ⟨rfl, z⟩) (fun _ h => .inl h)
    fun _ _ _ => .inl rfl
  have ren (o : Option Bytes) (w₁ : World G) (z : Stands) (h : w₁.sessions[c]? = some { e with stands := z }) : named w₁ c (idBy X r y) o = w₁ := by
    unfold named; split
    · rw [List.modify_eq_set_getElem?' h (by rw [hid, ← hi])]
    · rfl
  rcases o with ⟨h | ⟨z, H'⟩, L⟩ | ⟨m, g', L⟩
  · obtain ⟨a, rfl, nm, -, z⟩ := hv
    obtain ⟨no, form⟩ := kinds h L rfl a nm
    rw [if_neg no] at kp
    have o := RF.1 a nm
    refine ⟨o, ?_⟩
    have lt := (List.getElem?_eq_some_iff.1 he).1
    have T₁ := closes none r.replies (same z)
    have := T₁.erase (c := c) (e := { e with stands := .ended }) (List.getElem?_set_self lt) (List.getElem?_set_self (T.seen ▸ lt)) (b := b) (e₀ := e₀)
      ((List.getElem?_set_ne fun v => by subst v; cases he.symm.trans h₀; exact nr _ h1).trans h₀) h1 kp rfl P ⟨nk, ni⟩ (hf x)
    unfold Seen.answered
    dsimp only
    rw [← o, if_neg (by rcases form with v | ⟨v, -⟩ | ⟨_, v⟩ <;> simp [v]), if_neg fun q => by
      rcases form with v | ⟨-, v⟩ | ⟨_, v⟩
      exacts [(nomatch v.symm.trans q.1), RU v ((calm _ _).2 q.2), (nomatch v.symm.trans q.1)]]
    rw [ren _ _ (f x) (List.getElem?_set_self (by simpa using lt))]
    convert this using 1
    · simp only [named, World.put, Option.isSome_none, Bool.false_eq_true, if_false]
      rw [List.set_comm _ _ (fun v : c = b => by subst v; cases he.symm.trans h₀; exact nr _ h1), List.set_set]
    · refine Prod.ext rfl (List.ext_getElem? fun j => ?_)
      simp only [List.getElem?_map, P.2]
      by_cases q : c = j
      · subst q; rw [List.getElem?_set_self (T.seen ▸ lt), hr]; simp [P.2]
      · rw [List.getElem?_set_ne q]
  · obtain ⟨v, m, rfl, en', -, zz⟩ := hv
    dsimp only
    rw [kept rfl]
    unfold Seen.answered
    dsimp only
    rcases en v _ z H' en' with rfl | ⟨a, rfl, q⟩
    · refine ⟨RF.1.symm, ?_⟩
      rw [RF.1, if_pos (by simpa [shown] using RU.1), decide_eq_true (show r.replies + 1 = _ by have := RU.2; unfold Seen.rounds at hleft; omega)]
      exact closes _ _ (same zz)
    · refine ⟨q ▸ RF.1.symm, ?_⟩
      rw [RF.1, if_neg (by simp [shown]), if_pos ⟨rfl, (calm _ _).1 RU⟩]
      exact closes _ _ (same zz)
  · unfold Steps at hv
    rcases z : L.stored with _ | z' <;> simp only [z] at hv
    swap
    · obtain ⟨_, _, -, -, kp, -⟩ := hv; exact kp.elim
    obtain ⟨v, rfl, bm, A'⟩ := hv
    dsimp only
    rw [kept rfl]
    have lp : 0 < left := by rcases left with _ | left; exacts [RU.2.elim, Nat.succ_pos _]
    have sb : seenBy X r y (replyAt k X ch u s c y).1 = { r with replies := r.replies + 1, dropped := false } := by
      unfold seenBy; dsimp only; rw [out, RF.1, hid, ← hi, ← p3]; simp [servedBy, P.1]
    refine ⟨(congrArg some bm).trans RF.1.symm, ?_⟩
    unfold Seen.answered
    dsimp only
    rw [if_pos (by rw [RF.1]; simpa using RU.1), decide_eq_false (show ¬ r.replies + 1 = _ by unfold Seen.rounds at hleft; omega)]
    refine T.answer (w₁ := w.put c e (f x)) (out := some (bytes v.val)) (r' := { r with replies := r.replies + 1, dropped := false }) he hr nr fresh ⟨rfl, rfl, ⟨rfl, rfl, rfl⟩, ids _⟩ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      (fun m => by rcases hf x with ⟨_, q⟩ | ⟨_, q⟩ <;> rw [q] at m <;> exact m.elim) rfl SD
      (by unfold Placed; rcases hf x with ⟨_, q⟩ | ⟨_, q⟩ <;> rw [q] <;> exact P) (fun _ m => by rcases hf x with ⟨_, q⟩ | ⟨_, q⟩ <;> rw [q] at m <;> cases m)
      (.inl ⟨rfl, same z⟩) (fun _ h => .inl h) fun w' _ gr => stand x _ _ _ _ rfl ?_
    obtain ⟨e₁, i1, bt', i2, -, i4⟩ := gr.ready b e₀ bt nofun h₀ h1
    obtain ⟨p'', d1, d2, d3, d4⟩ := i4 H keep p' rd
    refine ⟨nk, nofun, e₁, i1, bt', i2, .inr ⟨H, keep, p₀, p'', g', A', d1, d2.trans k1, d3.trans k2, d4.trans k3,
      sb ▸ RF.2 w' _ (fun _ h => h.grow gr) rfl rfl rfl rfl, ?_⟩⟩
    rw [show Seen.rounds { r with replies := r.replies + 1, dropped := false } - (r.replies + 1) = left by show r.rounds - _ = _; omega]
    exact RU.2
omit T he hr fresh short hH live in
theorem long_rounds (bt) : letI := X.ext; ∀ H keep p p', Ready bt H keep p' → p'.key = p.key → p'.A = p.A → p'.maskedKey = p.maskedKey →
    (∃ ends, Rounds X none (Signs.long H keep p) (fun _ _ => False) ends (fun s y _ => (fun r => (r.1, r.2.1)) <$> moulin_helped.deposit.Long.round s bt y) ∧
      ∀ v m z H', ends v m z H' → z = .last m ∨ ∃ a, z = .done a ∧ m = []) ∧
    ∀ s g y, Signs.long H keep p s g → WP.spec (moulin_helped.deposit.Long.round s bt y) fun r => if Keeps r.1 then r.2.2 = bt else Signs.erased r.2.2 := by
  intro H keep p p' a1 a2 a3 a4
  obtain ⟨a, b⟩ := E.online.longRounds bt H keep p p' a1 a2 a3 a4
  exact ⟨⟨_, a, fun _ _ _ _ h => h.imp_right fun v => ⟨_, v⟩⟩, b⟩
omit T he hr fresh short hH live in
theorem short_rounds (bt) : letI := X.ext; ∀ H keep p p', Ready bt H keep p' → p'.key = p.key → p'.A = p.A → p'.maskedKey = p.maskedKey →
    (∃ ends, Rounds X none (Signs.short H keep p) (fun _ _ => False) ends (fun s y _ => (fun r => (r.1, r.2.1)) <$> moulin_helped.short.Short.round s bt y) ∧
      ∀ v m z H', ends v m z H' → z = .last m ∨ ∃ a, z = .done a ∧ m = []) ∧
    ∀ s g y, Signs.short H keep p s g → WP.spec (moulin_helped.short.Short.round s bt y) fun r => if Keeps r.1 then r.2.2 = bt else Signs.erased r.2.2 := by
  intro H keep p p' a1 a2 a3 a4
  obtain ⟨a, b⟩ := E.online.shortRounds bt H keep p p' a1 a2 a3 a4
  exact ⟨⟨_, a, fun _ _ _ _ h => h.imp (·.1) fun v => ⟨_, v.1, v.2.1⟩⟩, b⟩
set_option maxHeartbeats 600000 in
/-- The call that takes a reply, at a session that the relay has not dropped and that holds no ready batch. -/
theorem answered_live (nr : ∀ b, e.stands ≠ .ready b) : Answered Ready Signs k X n t s ch u c r y (w.round X c e (idBy X r y) y (arr _ (u 0))) := by
  obtain ⟨-, -, -, -, S⟩ := T.sessions c e r he hr
  have shut {δ : Type} {ready : δ → Option (MoulinHelped.OutputShares × MoulinHelped.ReadyBatch × Bytes)} (F : Tracks X w s ready c e r .ended) : ShutAt c s.1.1 ∧ Unkept c s :=
    F.resolve_left (by simp [live])
  have P := T.extra.placed c e r he hr
  unfold StandTie at S
  unfold Placed at P
  unfold World.round
  dsimp only
  revert S P
  rcases hs : e.stands with st | st | st | ⟨st, i⟩ | ⟨st, i⟩ | b | ⟨b, st⟩ | ⟨b, st⟩ | _ <;> dsimp only <;> intro S P
  · obtain ⟨a, At, g, MK, A, O, F⟩ := S
    have ⟨keeps, ends, R, C, k1, k2⟩ := MK
    have stand (x q w' s' e' r') (gr : Grown Ready Signs t.2 (some c) w s w' s') (A : At x q) (O : q.Open) (p : e'.party = e.party) (b : e'.base = e.base)
        (v : e'.stands = .key x) (F : Tracks X w' s' (fun _ => none) c e' r' q) : StandTie k X w' s' Ready Signs c e' r' := by
      unfold StandTie; rw [v]; exact ⟨b.trans a, At, q, p ▸ MK.grow gr, A, O, F⟩
    rcases g with g | g | _
    · refine answered_round E T he hr short fresh hH live R (fun _ h => Option.some.inj h) nr A F .key _ (hs ▸ trivial) P (fun _ => trivial)
        (fun x q w' s' e' r' gr A O p _ b v _ F => stand x q w' s' e' r' gr A O p b v F) (fun x v z g' p l kp A' J hl LT RA m L FL hz RF => ?_)
        fun x v m b H en _ => nomatch (k2 v m b H en).1
      obtain ⟨_, ⟨⟩, data, cm, hc, hsh⟩ := k1 v z kp
      refine answered_store E T he hr short fresh hH live C (hs ▸ trivial) hc hsh A' J hl LT RA P FL hz RF id ⟨nofun, nofun, nofun⟩ fun w' s' e' r' v _ tk C' la => ?_
      unfold StandTie; rw [v]
      exact ⟨tk ▸ (by have := LT.task.2; rw [a] at this; exact .inl this.2), At, C', la⟩
    · exact O.elim
    · obtain ⟨⟨_, x⟩, ⟨rfl, A'⟩, ev⟩ := w.after_spec (R.ended st (slice y) (arr _ (u 0)) A) _
      erw [ev]
      exact answered_shut T he hr fresh nr (shut F).1 (fun _ => hs ▸ trivial) P.1 ⟨nofun, nofun, fun _ => P.2⟩ nofun fun w' gr => stand x .ended w' s _ r gr A' trivial rfl rfl rfl (.inr (shut F))
  · obtain ⟨a, a', At, g, MK, A, O, F⟩ := S
    have ⟨keeps, ends, R, C, k1, k2⟩ := MK
    have stand (x q w' s' e' r') (gr : Grown Ready Signs t.2 (some c) w s w' s') (A : At x q) (O : q.Open) (p : e'.party = e.party) (tk : e'.task = e.task)
        (b : e'.base = e.base) (v : e'.stands = .move x) (F : Tracks X w' s' (fun _ => none) c e' r' q) : StandTie k X w' s' Ready Signs c e' r' := by
      unfold StandTie; rw [v]; exact ⟨b ▸ a, tk ▸ a', At, q, p ▸ MK.grow gr, A, O, F⟩
    rcases g with g | g | _
    · refine answered_round E T he hr short fresh hH live R (fun _ h => Option.some.inj h) nr A F .move _ (hs ▸ trivial) P (fun _ => trivial)
        (fun x q w' s' e' r' gr A O p tk b v _ F => stand x q w' s' e' r' gr A O p tk b v F) (fun x v z g' p l kp A' J hl LT RA m L FL hz RF => ?_)
        fun x v m b H en _ => ?_
      · obtain ⟨_, ⟨⟩, data, cm, hc, hsh⟩ := k1 v z kp
        refine answered_store E T he hr short fresh hH live C (hs ▸ trivial) hc hsh A' J hl LT RA P FL hz RF id ⟨nofun, nofun, nofun⟩ fun w' s' e' r' v _ tk C' la => ?_
        unfold StandTie; rw [v]
        exact ⟨tk ▸ a', At, C', la⟩
      · obtain ⟨⟨⟩, rfl⟩ := k2 v m b H en
        exact ⟨rfl, .inl ⟨nofun, rfl⟩⟩
    · exact O.elim
    · obtain ⟨⟨_, x⟩, ⟨rfl, A'⟩, ev⟩ := w.after_spec (R.ended st (slice y) (arr _ (u 0)) A) _
      erw [ev]
      exact answered_shut T he hr fresh nr (shut F).1 (fun _ => hs ▸ trivial) P.1 ⟨nofun, nofun, fun _ => P.2⟩ nofun fun w' gr => stand x .ended w' s _ r gr A' trivial rfl rfl rfl rfl (.inr (shut F))
  · obtain ⟨a, a', At, g, A, O, F, R, D⟩ := S
    have stand (x q w' s' e' r') (A : At x q) (O : q.Open) (tk : e'.task = e.task) (v : e'.stands = .batch x) (on : r'.online = r.online)
        (F : Tracks X w' s' some c e' r' q) : StandTie k X w' s' Ready Signs c e' r' := by
      unfold StandTie; rw [v]; exact ⟨tk ▸ a, on.trans a', At, q, A, O, F, R, D⟩
    rcases g with g | g | _
    · refine answered_round E T he hr short fresh hH live R nofun nr A F .batch _ (hs ▸ trivial) P (fun _ => trivial)
        (fun x q w' s' e' r' _ A O _ tk _ v on F => stand x q w' s' e' r' A O tk v on F) (fun _ _ _ _ _ _ kp => kp.elim) fun x v m b H en _ => ?_
      rcases b with ⟨keep, p, z⟩ | z
      · obtain ⟨rfl, bt, ⟨⟩, rd⟩ := en
        exact ⟨rfl, .inr ⟨_, keep, p, _, bt, rfl, rfl, rfl, rd, a⟩⟩
      · obtain ⟨rfl, rfl⟩ := en
        exact ⟨rfl, .inl ⟨nofun, rfl⟩⟩
    · exact O.elim
    · obtain ⟨⟨_, x⟩, ⟨rfl, A'⟩, ev⟩ := w.after_spec (R.ended st (slice y) (arr _ (u 0)) A) _
      erw [ev]
      exact answered_shut T he hr fresh nr (shut F).1 (st := .batch x) (fun _ => hs ▸ trivial) P.1 ⟨fun _ _ h => Stands.noConfusion h, fun _ _ h => Stands.noConfusion h, fun _ => P.2⟩
        (fun _ h => Stands.noConfusion h) fun w' gr => stand x .ended w' s _ r A' trivial rfl rfl rfl (.inr (shut F))
  · obtain ⟨-, At, C, f, A, F, v, h1, h2, h3⟩ := S
    exact answered_confirm E T he hr short fresh hH live C nr A F h1 h2 h3 P.1
  · obtain ⟨-, At, C, f, A, F, v, h1, h2, h3⟩ := S
    exact answered_confirm E T he hr short fresh hH live C nr A F h1 h2 h3 P.1
  · exact absurd hs (nr b)
  · have ⟨_, _, ⟨_, _, _, _, _⟩, h₀, bt, h1, _⟩ := S
    cases h1
    rw [show w.sessions[b]? = _ from h₀]
    letI := X.ext
    exact answered_online E T he hr short fresh hH live nr P S h₀ rfl (round := fun s y => moulin_helped.deposit.Long.round s bt y) (.signs b) (fun _ => .inl ⟨_, rfl⟩) (fun x w' s' e' r' v h => by unfold StandTie; rw [v]; exact h)
      (long_rounds E bt)
  · have ⟨_, _, ⟨_, _, _, _, _⟩, h₀, bt, h1, _⟩ := S
    cases h1
    rw [show w.sessions[b]? = _ from h₀]
    letI := X.ext
    exact answered_online E T he hr short fresh hH live nr P S h₀ rfl (round := fun s y => moulin_helped.short.Short.round s bt y) (.briefs b) (fun _ => .inr ⟨_, rfl⟩) (fun x w' s' e' r' v h => by unfold StandTie; rw [v]; exact h)
      (short_rounds E bt)
  · have := answered_shut (ch := ch) (u := u) T he hr fresh nr (S.resolve_left (by simp [live])).1 (st := .ended) nofun
      (Bool.eq_false_iff.2 fun o => nomatch live.symm.trans (P o)) ⟨nofun, nofun, fun v => absurd rfl v⟩ nofun fun _ _ => S
    rwa [show w.put c e .ended = w from by unfold World.put; rw [← hs, set_same he]] at this
omit hH live fresh
set_option maxHeartbeats 400000 in
/-- At a session that the relay has dropped, the call shows nothing. -/
theorem dropped_round (gone : r.dropped = true) (id : Bytes) : ∃ w', w.round X c e id y (arr _ (u 0)) = (none, w') ∧ Tied k X Ready Signs (n + 1) w' t s := by
  obtain ⟨p1, p2, p3, p4, S⟩ := T.sessions c e r he hr
  have P := T.extra.placed c e r he hr
  have put {st : Stands} (nr : ∀ b, e.stands ≠ .ready b) (mk : st.Making → e.stands.Making) (P' : Placed c { e with stands := st } r) (nr' : ∀ b, st ≠ .ready b)
      (stand : Grown Ready Signs t.2 (some c) w s (w.put c e st) s → StandTie k X (w.put c e st) s Ready Signs c { e with stands := st } r) :
      Tied k X Ready Signs (n + 1) (w.put c e st) t s := by
    have g : Grown Ready Signs t.2 (some c) w s (w.put c e st) s := .put (.refl' _ _) T.well.names rfl rfl (List.prefix_refl _) he nr mk rfl
    refine T.next g T.well T.whole T.count T.committees T.once (fun _ h => .inl h) (T.links.trans List.length_set.symm) (T.seen.trans List.length_set.symm)
      (fun a x z hx hz => ?_) (T.distinct_put he mk) T.lengths (fun _ h => .inl h) (T.started.imp fun _ _ h => h.grow g) (fun _ h => .inl h)
      (fun _ h => h) (fun _ h => h) (fun _ h => .inl h) (T.runs.trans (Nat.le_succ _)) T.led T.rings (T.met.trans (by omega))
      (set_same hr ▸ T.extra.put he hr rfl rfl P' ⟨rfl, rfl, rfl⟩ (fun b v => absurd v (nr' b)) fun _ h => .inl h)
    by_cases v : c = a
    · subst v; cases set_self he hx; cases hr.symm.trans hz; exact .inr ⟨p1, p2, p3, p4, stand g⟩
    · exact .inl ⟨fun z => v (Option.some.inj z), (List.getElem?_set_ne v).symm.trans hx, hz⟩
  have over' {δ : Type} {ready : δ → Option (MoulinHelped.OutputShares × MoulinHelped.ReadyBatch × Bytes)} {g} (F : Tracks X w s ready c e r g) : g = .ended := by
    cases g
    exacts [(nomatch gone.symm.trans F.1), (nomatch gone.symm.trans F.1), rfl]
  have kept {b : ℕ} (cb : c ≠ b) (st) : (w.put c e st).sessions[b]? = w.sessions[b]? := List.getElem?_set_ne cb
  unfold StandTie at S
  unfold Placed at P
  unfold World.round
  dsimp only
  revert S P
  rcases hs : e.stands with st | st | st | ⟨st, i⟩ | ⟨st, i⟩ | b | ⟨b, st⟩ | ⟨b, st⟩ | _ <;> dsimp only <;> intro S P
  · obtain ⟨a, At, g, MK, A, O, F⟩ := S
    have ⟨_, _, R, _⟩ := MK
    cases over' F
    obtain ⟨⟨_, x⟩, ⟨rfl, A'⟩, ev⟩ := w.after_spec (R.ended st (slice y) (arr _ (u 0)) A) _
    exact ⟨_, ev, put (by simp [hs]) (fun _ => hs ▸ trivial) P nofun fun gr => ⟨a, At, _, MK.grow gr, A', trivial, .inl gone⟩⟩
  · obtain ⟨a, a', At, g, MK, A, O, F⟩ := S
    have ⟨_, _, R, _⟩ := MK
    cases over' F
    obtain ⟨⟨_, x⟩, ⟨rfl, A'⟩, ev⟩ := w.after_spec (R.ended st (slice y) (arr _ (u 0)) A) _
    exact ⟨_, ev, put (by simp [hs]) (fun _ => hs ▸ trivial) P nofun fun gr => ⟨a, a', At, _, MK.grow gr, A', trivial, .inl gone⟩⟩
  · obtain ⟨a, a', At, g, A, O, F, R, D⟩ := S
    cases over' F
    obtain ⟨⟨_, x⟩, ⟨rfl, A'⟩, ev⟩ := w.after_spec (R.ended st (slice y) (arr _ (u 0)) A) _
    exact ⟨_, ev, put (by simp [hs]) (fun _ => hs ▸ trivial) P nofun fun _ => ⟨a, a', At, _, A', trivial, .inl gone, R, D⟩⟩
  · obtain ⟨-, _, -, _, -, F, -⟩ := S; exact nomatch over' F
  · obtain ⟨-, _, -, _, -, F, -⟩ := S; exact nomatch over' F
  · exact ⟨w, rfl, T.more⟩
  · obtain ⟨nk, ni, ⟨_, _, _, _, _⟩, h₀, bt, h1, ⟨-, er⟩ | ⟨_, _, _, _, _, -, -, -, -, -, F, -⟩⟩ := S
    swap
    · exact nomatch over' F
    cases h1
    have cb : c ≠ b := fun v => by subst v; cases he.symm.trans h₀; cases hs
    rw [show w.sessions[b]? = _ from h₀]
    obtain ⟨⟨z, st', b'⟩, ⟨e₁, e₂, -⟩, ev⟩ := w.after_spec ((E.online.erased bt er).2.2.1 st (slice y)) _
    obtain rfl : .Err .Task = z := e₁.symm
    obtain rfl : bt = b' := e₂.symm
    refine ⟨_, ev, ?_⟩
    rw [set_same h₀]
    refine put (st := .signs b st') (by simp [hs]) False.elim P nofun fun _ => ?_
    unfold StandTie
    exact ⟨nk, ni, _, (kept cb _).trans h₀, _, rfl, .inl ⟨gone, er⟩⟩
  · obtain ⟨nk, ni, ⟨_, _, _, _, _⟩, h₀, bt, h1, ⟨-, er⟩ | ⟨_, _, _, _, _, -, -, -, -, -, F, -⟩⟩ := S
    swap
    · exact nomatch over' F
    cases h1
    have cb : c ≠ b := fun v => by subst v; cases he.symm.trans h₀; cases hs
    rw [show w.sessions[b]? = _ from h₀]
    obtain ⟨⟨z, st', b'⟩, ⟨e₁, e₂, -⟩, ev⟩ := w.after_spec ((E.online.erased bt er).2.2.2 st (slice y)) _
    obtain rfl : .Err .Task = z := e₁.symm
    obtain rfl : bt = b' := e₂.symm
    refine ⟨_, ev, ?_⟩
    rw [set_same h₀]
    refine put (st := .briefs b st') (by simp [hs]) False.elim P nofun fun _ => ?_
    unfold StandTie
    exact ⟨nk, ni, _, (kept cb _).trans h₀, _, rfl, .inl ⟨gone, er⟩⟩
  · exact ⟨w, rfl, T.more⟩
omit he hr short

theorem tied_reply (c y) : Kept' k X Ready Signs n w t s ch u (.reply c y) := by
  unfold Kept'
  show (if y.length < 2 ^ 60 then w.reply X c y (arr _ (u 0)) else (none, w)).1 = _ ∧
    Tied k X Ready Signs (n + 1) (if y.length < 2 ^ 60 then w.reply X c y (arr _ (u 0)) else (none, w)).2 _ _
  have held (h : ∀ r, t.2[c]? = some r → ¬ (y.length < 2 ^ 60 ∧ ¬ r.dropped)) :
      relayAt k X ch (.reply c y) t s ⟨List.ofFn u, 0⟩ = ((none, t), s, ⟨List.ofFn u, 0⟩) := by
    unfold relayAt; obtain ⟨a, b⟩ := t; simp only [relayed] at h ⊢
    split
    · rw [if_neg (h _ ‹_›)]; rfl
    · rfl
  by_cases short : y.length < 2 ^ 60
  swap
  · rw [if_neg short, held fun _ _ c => short c.1]; exact ⟨rfl, T.more⟩
  rw [if_pos short]
  unfold World.reply
  rcases he : w.sessions[c]? with _ | e
  · rw [held fun r h => absurd (List.getElem?_eq_some_iff.1 h).1 (by rw [T.seen]; exact not_lt.2 (List.getElem?_eq_none_iff.1 he))]
    exact ⟨rfl, T.more⟩
  obtain ⟨r, hr⟩ : ∃ r, t.2[c]? = some r := ⟨_, List.getElem?_eq_getElem (T.seen ▸ (List.getElem?_eq_some_iff.1 he).1)⟩
  obtain ⟨p1, p2, p3, -, S⟩ := T.sessions c e r he hr
  dsimp only
  rw [show e.id.getD (List.ofFn (X.call (.hash (sessionInput e.task y)))) = idBy X r y by unfold idBy; rw [p2, p3]]
  have twin : (∃ e' ∈ w.sessions, e'.party = e.party ∧ e'.id = some (idBy X r y)) ↔ ∃ r' ∈ t.2, r'.party = r.party ∧ r'.id = some (idBy X r y) := by
    constructor <;> rintro ⟨x, hx, a, b⟩ <;> obtain ⟨j, lt, rfl⟩ := List.mem_iff_getElem.1 hx
    · obtain ⟨q1, -, q3, -⟩ := T.sessions j _ _ (List.getElem?_eq_getElem lt) (List.getElem?_eq_getElem (T.seen ▸ lt))
      exact ⟨_, List.getElem_mem _, q1.trans (a.trans p1.symm), q3.trans b⟩
    · obtain ⟨q1, -, q3, -⟩ := T.sessions j _ _ (List.getElem?_eq_getElem (T.seen ▸ lt)) (List.getElem?_eq_getElem lt)
      exact ⟨_, List.getElem_mem _, q1.symm.trans (a.trans p1), q3.symm.trans b⟩
  have nr (h : e.id = none) (b) (v : e.stands = .ready b) : False := by
    unfold StandTie at S; rw [v] at S
    exact S.2.1 h
  cases gone : r.dropped
  swap
  · rw [held fun r' h c => c.2 (by cases hr.symm.trans h; exact gone)]
    split
    · have := T.ends he hr (nr ‹_ ∧ _›.1) (d := r.dropped) T.well (.refl' _ _) rfl rfl rfl rfl rfl rfl (.inl gone) fun _ => gone
      rw [set_same hr] at this
      exact ⟨rfl, this⟩
    · obtain ⟨w', a, b⟩ := dropped_round (u := u) (y := y) E T he hr short gone (idBy X r y)
      rw [a]; exact ⟨rfl, b⟩
  rw [relay_reply hr ⟨short, by simp [gone]⟩]
  by_cases no : e.id = none ∧ ∃ e' ∈ w.sessions, e'.party = e.party ∧ e'.id = some (idBy X r y)
  · rw [if_pos no, if_pos ⟨p3.trans no.1, twin.1 no.2⟩]
    exact ⟨rfl, T.ends he hr (nr no.1) T.well (.refl' _ _) rfl rfl rfl rfl rfl rfl (.inl rfl) fun _ => rfl⟩
  rw [if_neg no, if_neg (c := r.id = none ∧ ∃ e' ∈ t.2, e'.party = r.party ∧ e'.id = some (idBy X r y)) fun c => no ⟨p3.symm.trans c.1, twin.2 c.2⟩]
  by_cases rd : ∃ b, e.stands = .ready b
  · obtain ⟨b, v⟩ := rd
    unfold StandTie at S; rw [v] at S
    have P := T.extra.placed c e r he hr
    unfold Placed at P; rw [v] at P
    obtain ⟨-, _, _, _, _, -, -, C, -⟩ := S.2.2.resolve_left fun h => nomatch gone.symm.trans h.1
    have q : w.round X c e (idBy X r y) y (arr _ (u 0)) = (none, w) := by unfold World.round; rw [v]
    rw [q, wire_closed_reply k X ch (hedged s 3).1.1 _ _ C]
    have o : relayShows r (servedBy X r (idBy X r y) y) none = none := by simp [relayShows]
    have z : seenBy X r y none = r := by unfold seenBy; dsimp only; rw [o]; rfl
    dsimp only
    rw [o, z, set_same hr, if_neg (show ¬ r.online = true by simp [P.1])]
    exact ⟨rfl, (T.hedged 3).more⟩
  · exact answered_live (ch := ch) E (T.hedged 3) he hr short (fun v x hx a b => no ⟨v, x, hx, a, b⟩) (host_line T _ 3 0) gone fun b v => rd ⟨b, v⟩
end Refine.Helped
