import Refine.MoulinMajority.Join.KeepsStep
import Refine.MoulinMajority.Join.KeepsWin
/-! # A reply keeps the tie -/
noncomputable section
namespace Refine.Moulin
open Rust hiding le
open Classical Finset Shared.Games Moulin.Proof Common Aeneas.Std moulin_majority
variable {G : MoulinMajority.Setup} {k : MoulinMajority.Kit G} {X : Tables} {Ready : sign.Batch → Here G → MoulinMajority.OutputShares → MoulinMajority.ReadyBatch → Prop}
  {Signs : Here G → MoulinMajority.OutputShares → MoulinMajority.ReadyBatch → sign.Signing → Stage G (Last Bool) → Prop} {M n : ℕ} {w : World G} {t : Count × List (Seen G)}
  {s : OnState G} {ch : Pick} {u : Fin 2 → Fin 64 → Fin 256}

variable {c : ℕ} {e : Session G} {r : Seen G} {y : Bytes} {δ σ τ : Type} {ready : δ → Option (MoulinMajority.OutputShares × MoulinMajority.ReadyBatch)}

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
theorem seen_fields (X : Tables) (r : Seen G) (y m) : (seenBy X r y m).party = r.party ∧ (seenBy X r y m).task = r.task ∧ (seenBy X r y m).online = r.online ∧
    (seenBy X r y m).id = if (relayShows r (servedBy X r (idBy X r y) y) m).isSome then some (idBy X r y) else r.id := by
  unfold seenBy; dsimp only; split <;> exact ⟨rfl, rfl, rfl, rfl⟩

/-- The tie after a reply that the relay passes on, from the state in which the call leaves session c. -/
theorem Tied.answer (T : Tied k X Ready Signs n w t s) (he : w.sessions[c]? = some e) (hr : t.2[c]? = some r) (nr : ∀ b, e.stands ≠ .ready b)
    (fresh : e.id = none → ∀ x ∈ w.sessions, x.party = e.party → x.id ≠ some (idBy X r y)) {w₁ : World G} {st : Stands} {out : Option Bytes}
    (ho : out = relayShows r (servedBy X r (idBy X r y) y) (replyAt k X ch u s c y).1)
    (hw : w₁.seeds = w.seeds ∧ w₁.committees = w.committees ∧ w₁.signed = w.signed ∧ w₁.count = w.count ∧ w₁.broke = w.broke ∧
      w₁.sessions = w.sessions.set c { e with stands := st }) (mk : st.Making → e.stands.Making) {s' : OnState G} (hs : s' = joined (replyAt k X ch u s c y).2.1)
    (recs : w₁.shares = w.shares ∧ s'.1.1.stored = s.1.1.stored ∧ s'.1.2.2.2.stored = s.1.2.2.2.stored ∨ ∃ z a v, w₁.shares = z :: w.shares ∧
      s'.1.1.stored = a :: s.1.1.stored ∧ s'.1.2.2.2.stored = v :: s.1.2.2.2.stored ∧ (∀ v' ∈ s.1.2.2.2.stored, v.1 = v'.1 → v.2.1 ≠ v'.2.1) ∧
      ∀ w', w'.sessions = w.sessions.set c (renamed e st (idBy X r y) out) → Grown Ready (some c) w s w' s' → Stores X w' s' z a v)
    (reported : ∀ i ∈ w₁.reported, i ∈ w.reported ∨ ∃ v ∈ s'.1.2.2.2.stored.reverse[i]?, (v.1, v.2.1) ∈ s'.1.2.2.2.reports)
    (stand : ∀ w', Grown Ready (some c) w s w' s' → StandTie k X w' s' Ready Signs c (renamed e st (idBy X r y) out)
      (seenBy X r y (replyAt k X ch u s c y).1)) :
    Tied k X Ready Signs (n + 1) (named w₁ c (idBy X r y) out) (t.1, t.2.set c (seenBy X r y (replyAt k X ch u s c y).1)) s' := by
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hw
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩ := named_put he a6 (idBy X r y) out
  obtain ⟨-, -, p3, -⟩ := T.sessions c e r he hr
  obtain ⟨f1, f2, -, f4⟩ := seen_fields X r y (replyAt k X ch u s c y).1
  refine T.replied he hr nr hs ⟨b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4, b5.trans a5, b0⟩ ⟨rfl, rfl⟩ ⟨f1, f2, by rw [f4, ← ho, p3]; rfl⟩ ?_ mk
    (recs.imp (b6 ▸ id) fun ⟨z, a, v, q1, q2, q3, q4, q5⟩ => ⟨z, a, v, b6.trans q1, q2, q3, q4, q5 _ b0⟩) (b7 ▸ reported) (stand _)
  unfold renamed
  dsimp only
  split
  · rcases v : e.id with _ | i
    · exact .inr ⟨rfl, _, rfl, fresh v⟩
    · exact .inl (by unfold idBy; rw [p3, v]; rfl)
  · exact .inl rfl

/-- A share that a session stores on this reply stands in the game's records. -/
theorem stored_row (E : Env k X Ready Signs M) (T : Tied k X Ready Signs n w t s) (he : w.sessions[c]? = some e) (mk : e.stands.Making)
    {p : Paused G (Last δ)} {l : MoulinMajority.Link G} (J : Joined k.K ready s c p) (hl : s.1.1.links[c]? = some l) (LT : LinkTie w s e r l) {s' : OnState G}
    {o : Outcome G (Last δ)} {x : Stored} (F : Filed s s' c p o) (hx : o.line.stored = some x) {sh : committee.Share} {data cm}
    (hc : (G.committee e.party, data, cm) ∈ w.committees) (hsh : ∀ key : MoulinMajority.KeyInfo, key.committee = G.committee e.party → key.rho = x.rho → key.t = x.T → ShareIs X sh e.party key data x)
    {id : Bytes} (hid : e.id = some id) {st : Stands} (nm : ¬ st.Making) (out) :
    ∃ a v, s'.1.1.stored = a :: s.1.1.stored ∧ s'.1.2.2.2.stored = v :: s.1.2.2.2.stored ∧ (∀ v' ∈ s.1.2.2.2.stored, v.1 = v'.1 → v.2.1 ≠ v'.2.1) ∧
      v.1 = e.party ∧ Reporting c s' v.2.1 ∧ ∀ w', w'.sessions = w.sessions.set c (renamed e st id out) → Grown Ready (some c) w s w' s' →
        Stores X w' s' ⟨e.party, sh, e.base.elim id (·.origin), e.base.elim w.shares.length (·.root), id⟩ a v := by
  unfold Filed at F
  rw [hx] at F
  obtain ⟨key, l₀, i, a, h₀, hat, ha, r1, r2, k1, k2, k3, k4, ⟨s1, -, s3, s4⟩, rep, -, k5, k6⟩ := F
  cases hl.symm.trans h₀
  obtain ⟨l₁, h₁, hS, -, ok⟩ := J.link
  cases hl.symm.trans h₁
  obtain ⟨n2, keep, LI⟩ := J.late hl hat ha
  have sH : p.H.l.party = e.party := hS.party.symm.trans LT.party
  obtain rfl : id = l.sid := Option.some.inj (hid.symm.trans (LT.id (by omega)))
  obtain ⟨-, I, hI, i1, i2⟩ := (T.well.sound.late a (List.mem_of_getElem? ha)).1
  have sid : List.ofFn I.1.2.2 = l.sid := by rw [i1, LI.rid.1, hS.rid]; exact ofFn_fix _ _ LI.rid.2.1
  have mem := List.mem_of_getElem? he
  have tt := LT.task.2
  have home : key.committee = G.committee e.party := by
    revert tt; rcases e.base with _ | z
    · rintro ⟨v, -⟩; rw [← hS.t, v] at k3; exact (Option.some.inj k3).symm
    · rintro ⟨key₀, -, ⟨S, ρ, v, -⟩ | ⟨S, K, v, -⟩⟩
      · rw [← hS.t, v] at k3; cases k3
        exact (Finset.mem_filter.1 (sH ▸ s4 S key₀ _ (hS.t ▸ v))).2.symm
      · rcases v with v | v <;> [rw [← hS.t, v] at k3; rw [← hS.t, v.1] at k3] <;> [skip; rcases K with ⟨_, _ | _, _⟩] <;> cases k3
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
      rw [List.mem_append, MoulinMajority.Task.partyList, MoulinMajority.Task.receiverList, Finset.mem_sort, Finset.mem_sort]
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
      rw [s3 _ (hS.t ▸ v)]
      exact filter_place _ _ _ _ hI (i2 (by rw [LI.task, ← hS.t, v]))
    · rintro ⟨key₀, ⟨b, v₀, m, rfl⟩, ⟨S, ρ, v, -⟩ | ⟨S, K, v, -⟩⟩
      · rw [(k4 S _ ρ (hS.t ▸ v)).1]; exact ((T.stores _ m).grow g).origin
      · rcases v with v | v <;> [rw [← hS.t, v] at k3; rw [← hS.t, v.1] at k3] <;> [skip; rcases K with ⟨_, _ | _, _⟩] <;> cases k3
  · dsimp only
    revert tt; rcases e.base with _ | z
    · intro _
      refine ⟨(e.party, key, x.share), ?_, rfl⟩
      rw [r1, List.reverse_cons, ← T.lengths.2, ← List.length_reverse, Option.mem_def]; exact List.getElem?_concat_length
    · rintro ⟨key₀, ⟨b, v₀, m, rfl⟩, ⟨S, ρ, v, -⟩ | ⟨S, K, v, -⟩⟩
      · rw [(k4 S _ ρ (hS.t ▸ v)).1]; exact ((T.stores _ m).grow g).root
      · rcases v with v | v <;> [rw [← hS.t, v] at k3; rw [← hS.t, v.1] at k3] <;> [skip; rcases K with ⟨_, _ | _, _⟩] <;> cases k3
  · refine ⟨I, prefix_at g.passed (s1 ▸ hI), by rw [sid]; exact g.ids e mem _ hid, fun e' he' q1 q2 => ?_⟩
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 he'
    rw [hw] at hj
    by_cases v : c = j
    · subst v; cases set_self he hj; exact nm
    · rw [List.getElem?_set_ne v] at hj
      exact absurd (T.distinct c j e e' he hj mk q1 (q2.trans (sid ▸ hid.symm)) (by rw [hid]; nofun)) (Ne.symm v)

variable (Ready Signs) in
/-- What a reply must give: the same bytes on both sides, and the tie. -/
def Answered (k : MoulinMajority.Kit G) (X : Tables) (n : ℕ) (t : Count × List (Seen G)) (s : OnState G) (ch : Pick) (u : Fin 2 → Fin 64 → Fin 256)
    (c : ℕ) (r : Seen G) (y : Bytes) (z : Option Bytes × World G) : Prop :=
  z.1 = relayShows r (servedBy X r (idBy X r y) y) (replyAt k X ch u s c y).1 ∧ Tied k X Ready Signs (n + 1) (named z.2 c (idBy X r y) z.1)
    (t.1, t.2.set c (seenBy X r y (replyAt k X ch u s c y).1)) (joined (replyAt k X ch u s c y).2.1)
variable (E : Env k X Ready Signs M) (T : Tied k X Ready Signs n w t s) (he : w.sessions[c]? = some e) (hr : t.2[c]? = some r)
  (short : y.length < 2 ^ 60) (fresh : e.id = none → ∀ x ∈ w.sessions, x.party = e.party → x.id ≠ some (idBy X r y))
  (hH : HostIs k (lineOf k w e.party 3 u).host e.party (s.1.2.2, s.2) ⟨List.ofFn u, 0⟩) (live : r.dropped = false)
include T he hr fresh
/-- A closed link shows nothing, and the call aborts out of turn. -/
theorem answered_shut (nr : ∀ b, e.stands ≠ .ready b) (h : ShutAt c s.1.1) {st : Stands} (mk : st.Making → e.stands.Making)
    (stand : ∀ w', Grown Ready (some c) w s w' s → StandTie k X w' s Ready Signs c { e with stands := st } r) :
    Answered Ready Signs k X n t s ch u c r y (none, w.put c e st) := by
  have q : replyAt k X ch u s c y = (none, (s.1.1, s.1.2.2, s.2), ⟨List.ofFn u, 0⟩) := wire_closed_reply k X ch _ _ _ h _ _
  have o : none = relayShows r (servedBy X r (idBy X r y) y) (replyAt k X ch u s c y).1 := by rw [q]; simp [relayShows]
  refine ⟨o, T.answer (w₁ := w.put c e st) he hr nr fresh o ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ mk rfl (.inl (by rw [q]; exact ⟨rfl, rfl, rfl⟩)) (fun _ h => .inl h) ?_⟩
  have v : seenBy X r y (replyAt k X ch u s c y).1 = r := by unfold seenBy; dsimp only; rw [← o]; rfl
  rw [v, q]; exact stand
include E short hH live
/-- A round of a session that waits. f is the state after a message or an abort, and done the world after a result. -/
theorem answered_round {At : σ → Stage G (Last δ) → Prop} {keeps ends round kem} (R : Rounds X kem At keeps ends round)
    (hk : ∀ v ∈ kem, w.seeds (k.host e.party) = v) (nr : ∀ b, e.stands ≠ .ready b) {st : σ} {g} (A : At st (.waits g))
    (F : Tracks X w s ready c e r (.waits g)) (f : σ → Stands) (done : σ → τ → World G) (mk : ∀ x, (f x).Making → e.stands.Making)
    (stand : ∀ x q w' s' e' r', Grown Ready (some c) w s w' s' → At x q → q.Open → e'.party = e.party → e'.task = e.task → e'.base = e.base →
      e'.stands = f x → r'.online = r.online → Tracks X w' s' ready c e' r' q → StandTie k X w' s' Ready Signs c e' r')
    (kept : ∀ x v z g' p l, keeps v z → At x (.confirms g') → Joined k.K ready s c p → s.1.1.links[c]? = some l → LinkTie w s e r l → ∀ m L,
      Filed s (joined (replyAt k X ch u s c y).2.1) c p (.wait m g' L) → L.stored = some z →
      Replied X ready w s (joined (replyAt k X ch u s c y).2.1) c e (seenBy X r y (replyAt k X ch u s c y).1) (idBy X r y)
        (relayShows r (servedBy X r (idBy X r y) y) (replyAt k X ch u s c y).1) (.wait m g' L) →
      Answered Ready Signs k X n t s ch u c r y (some (m.getD []), done x v))
    (ended : ∀ x v m b H, ends v m b H → At x .ended → m = (shown b).getD [] ∧ ((∀ a, b = .done a → ready a = none) ∧ done x v = w.put c e (f x) ∨
      ∃ a keep p bt, b = .done a ∧ ready a = some (keep, p) ∧ done x v = w.put c e (.ready bt) ∧ Ready bt H keep p ∧ ¬ Keying e.task)) :
    Answered Ready Signs k X n t s ch u c r y (w.after (round st (slice y) (arr _ (u 0))) fun
      | (.Ok (.Send m), x) => (some (bytes m.val), w.put c e (f x)) | (.Ok (.Done v m), x) => (some (bytes m.val), done x v)
      | (.Err a, x) => (heard a, w.put c e (f x))) := by
  obtain ⟨-, p, l, rfl, J, U, hl, LT⟩ := F
  rw [E.kem] at J
  have RF := reply_facts (ch := ch) (y := y) E T he hr live J U hl LT hH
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
  have on := (seen_fields X r y (replyAt k X ch u s c y).1).2.2.1
  have same (h : o.line.stored = none) : (joined (replyAt k X ch u s c y).2.1).1.1.stored = s.1.1.stored ∧
      (joined (replyAt k X ch u s c y).2.1).1.2.2.2.stored = s.1.2.2.2.stored := by unfold Filed at FL; rw [h] at FL; exact FL.symm
  rcases o with ⟨h | ⟨b, H⟩, L⟩ | ⟨m, g', L⟩
  · obtain ⟨a, rfl, nm, A', z⟩ := hv
    exact ⟨RF.1 a nm, T.answer (w₁ := w.put c e (f x)) he hr nr fresh (RF.1 a nm) ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ (mk x) rfl (.inl ⟨rfl, same z⟩) (fun _ h => .inl h)
      fun w' gr => stand x .ended w' _ _ _ gr A' trivial rfl rfl rfl rfl on RF.2⟩
  · obtain ⟨v, m, rfl, en, A', z⟩ := hv
    obtain ⟨o1, o2, o3, o4, o5⟩ := RF
    obtain ⟨q, ⟨q1, q2⟩ | ⟨a, keep, pool, bt, q1, q2, q3, q4, q5⟩⟩ := ended x v _ b H en A'
    · have o := (congrArg some q).trans o1.symm
      show Answered _ _ _ _ _ _ _ _ _ _ _ _ (_, done x v)
      rw [q2]
      exact ⟨o, T.answer (w₁ := w.put c e (f x)) he hr nr fresh o ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ (mk x) rfl (.inl ⟨rfl, same z⟩) (fun _ h => .inl h)
        fun w' gr => stand x .ended w' _ _ _ gr A' trivial rfl rfl rfl rfl on (.inr ⟨o3, o4 q1⟩)⟩
    · have o := (congrArg some q).trans o1.symm
      show Answered _ _ _ _ _ _ _ _ _ _ _ _ (_, done x v)
      rw [q3]
      obtain ⟨En, l', a1, a2, a3⟩ := o5 a keep pool q1 q2
      refine ⟨o, T.answer (w₁ := w.put c e (.ready bt)) he hr nr fresh o ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ nofun rfl (.inl ⟨rfl, same z⟩) (fun _ h => .inl h) fun w' gr => ?_⟩
      have L' := a3 w' (renamed e (.ready bt) (idBy X r y) (some (bytes m.val))) (fun _ h => h.grow gr) rfl rfl rfl rfl
      exact ⟨q5, o2, H, keep, pool, l', q4, En, o3, a1, L', L'.party ▸ L'.old q5, a2⟩
  · unfold Steps at hv
    rcases z : L.stored with _ | z' <;> simp only [z] at hv
    · obtain ⟨v, rfl, bm, A'⟩ := hv
      have o := (congrArg some bm).trans RF.1.symm
      exact ⟨o, T.answer (w₁ := w.put c e (f x)) he hr nr fresh o ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ (mk x) rfl (.inl ⟨rfl, same z⟩) (fun _ h => .inl h)
        fun w' gr => stand x (.waits g') w' _ _ _ gr A' trivial rfl rfl rfl rfl on (RF.2 w' _ (fun _ h => h.grow gr) rfl rfl rfl rfl)⟩
    · obtain ⟨v', v, rfl, bm, kp, A'⟩ := hv
      show Answered _ _ _ _ _ _ _ _ _ _ _ _ (some (bytes v.val), done x v')
      rw [bm]
      exact kept x v' z' g' p l kp A' J hl LT m L FL z RF
/-- The last echo on a stored share. -/
theorem answered_confirm {At : σ → Stage G (Last Unit) → Prop} {confirm} (C : Confirming X (w.seeds (k.host e.party)) At confirm)
    (nr : ∀ b, e.stands ≠ .ready b) {st : σ} {g i} (A : At st (.confirms g)) (F : Tracks X w s (fun _ => none) c e r (.confirms g))
    {v} (hv : v ∈ s.1.2.2.2.stored.reverse[i]?) (hp : v.1 = e.party) (rep : Reporting c s v.2.1) :
    Answered Ready Signs k X n t s ch u c r y (w.after (confirm st (slice y)) fun
      | .Ok _ => (some [], { w.put c e .ended with reported := i :: w.reported }) | .Err a => (heard a, w.put c e .ended)) := by
  obtain ⟨-, p, l, rfl, J, U, hl, LT⟩ := F
  rw [E.kem] at J
  have RF := reply_facts (ch := ch) (y := y) E T he hr live J U hl LT hH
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
    exact ⟨RF.1 a nm, T.answer (w₁ := w.put c e .ended) he hr nr fresh (RF.1 a nm) ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ nofun rfl (.inl ⟨rfl, same z⟩) (fun _ h => .inl h)
      fun _ _ => RF.2⟩
  · obtain ⟨rfl, z, rfl⟩ := hx
    obtain ⟨o1, -, o3, o4, -⟩ := RF
    obtain ⟨l₀, h₀, hS, -⟩ := J.link
    cases hl.symm.trans h₀
    refine ⟨o1.symm, T.answer (w₁ := { w.put c e .ended with reported := i :: w.reported }) he hr nr fresh o1.symm ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ nofun rfl (.inl ⟨rfl, same z⟩) (fun j hj => ?_)
      fun _ _ => .inr ⟨o3, o4 fun _ _ => rfl⟩⟩
    rcases List.mem_cons.1 hj with rfl | hj
    · exact .inr ⟨v, (same z).2 ▸ hv, by rw [hp, ← LT.party, hS.party]; exact RP _ rep ⟨_, _, rfl⟩⟩
    · exact .inl hj
  · exact hx.elim
/-- The case of a store, for key generation and resharing alike. -/
theorem answered_store {At : σ → Stage G (Last Unit) → Prop} {confirm} (C : Confirming X (w.seeds (k.host e.party)) At confirm) (mk : e.stands.Making)
    {sh : committee.Share} {z : Stored} {data cm} (hc : (G.committee e.party, data, cm) ∈ w.committees)
    (hsh : ∀ key : MoulinMajority.KeyInfo, key.committee = G.committee e.party → key.rho = z.rho → key.t = z.T → ShareIs X sh e.party key data z) {x : σ} {g' p l m L}
    (A : At x (.confirms g')) (J : Joined k.K (fun _ : Unit => none) s c p) (hl : s.1.1.links[c]? = some l) (LT : LinkTie w s e r l)
    (FL : Filed s (joined (replyAt k X ch u s c y).2.1) c p (.wait m g' L)) (hz : L.stored = some z)
    (RF : Replied X (fun _ : Unit => none) w s (joined (replyAt k X ch u s c y).2.1) c e (seenBy X r y (replyAt k X ch u s c y).1) (idBy X r y)
      (relayShows r (servedBy X r (idBy X r y) y) (replyAt k X ch u s c y).1) (.wait m g' L)) {st : Stands} (nm : ¬ st.Making)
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
  refine ⟨RF.1.symm, T.answer (w₁ := (w.store e (idBy X r y) sh).put c e st) he hr (fun _ h => by rw [h] at mk; exact mk) fresh RF.1.symm ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ (absurd · nm) rfl
    (.inr ⟨_, a, v, rfl, q1, q2, q3, q6⟩) (fun _ h => .inl h) fun w' gr => stand w' _ _ _ rfl rfl rfl (gr.seeds ▸ C)
      ⟨g', A, RF.2 w' _ (fun _ h => h.grow gr) rfl rfl rfl rfl, v, ?_, q4, q5⟩⟩
  rw [q2, List.reverse_cons, ← T.lengths.2, ← List.length_reverse, Option.mem_def]; exact List.getElem?_concat_length
/-- The call that takes a reply, at a session that the relay has not dropped and that holds no ready batch. -/
theorem answered_live (nr : ∀ b, e.stands ≠ .ready b) : Answered Ready Signs k X n t s ch u c r y (w.round X c e (idBy X r y) y (arr _ (u 0))) := by
  obtain ⟨-, -, -, -, S⟩ := T.sessions c e r he hr
  have shut {δ : Type} {ready : δ → Option (MoulinMajority.OutputShares × MoulinMajority.ReadyBatch)} (F : Tracks X w s ready c e r .ended) : ShutAt c s.1.1 ∧ Unkept c s :=
    F.resolve_left (by simp [live])
  unfold StandTie at S
  unfold World.round
  dsimp only
  revert S
  rcases hs : e.stands with st | st | st | ⟨st, i⟩ | ⟨st, i⟩ | b | ⟨b, st⟩ | _ <;> dsimp only <;> intro S
  · obtain ⟨a, At, g, MK, A, O, F⟩ := S
    have ⟨keeps, ends, R, C, k1, k2⟩ := MK
    have stand (x q w' s' e' r') (gr : Grown Ready (some c) w s w' s') (A : At x q) (O : q.Open) (p : e'.party = e.party) (b : e'.base = e.base)
        (v : e'.stands = .key x) (F : Tracks X w' s' (fun _ => none) c e' r' q) : StandTie k X w' s' Ready Signs c e' r' := by
      unfold StandTie; rw [v]; exact ⟨b.trans a, At, q, p ▸ MK.grow gr, A, O, F⟩
    rcases g with g | g | _
    · refine answered_round E T he hr short fresh hH live R (fun _ h => Option.some.inj h) nr A F .key _ (fun _ _ => hs ▸ trivial)
        (fun x q w' s' e' r' gr A O p _ b v _ F => stand x q w' s' e' r' gr A O p b v F) (fun x v z g' p l kp A' J hl LT m L FL hz RF => ?_)
        fun x v m b H en _ => nomatch (k2 v m b H en).1
      obtain ⟨_, ⟨⟩, data, cm, hc, hsh⟩ := k1 v z kp
      refine answered_store E T he hr short fresh hH live C (hs ▸ trivial) hc hsh A' J hl LT FL hz RF id fun w' s' e' r' v _ tk C' la => ?_
      unfold StandTie; rw [v]
      exact ⟨tk ▸ (by have := LT.task.2; rw [a] at this; exact .inl this.2), At, C', la⟩
    · exact O.elim
    · obtain ⟨⟨_, x⟩, ⟨rfl, A'⟩, ev⟩ := w.after_spec (R.ended st (slice y) (arr _ (u 0)) A) _
      erw [ev]
      exact answered_shut T he hr fresh nr (shut F).1 (fun _ => hs ▸ trivial) fun w' gr => stand x .ended w' s _ r gr A' trivial rfl rfl rfl (.inr (shut F))
  · obtain ⟨a, a', At, g, MK, A, O, F⟩ := S
    have ⟨keeps, ends, R, C, k1, k2⟩ := MK
    have stand (x q w' s' e' r') (gr : Grown Ready (some c) w s w' s') (A : At x q) (O : q.Open) (p : e'.party = e.party) (tk : e'.task = e.task)
        (b : e'.base = e.base) (v : e'.stands = .move x) (F : Tracks X w' s' (fun _ => none) c e' r' q) : StandTie k X w' s' Ready Signs c e' r' := by
      unfold StandTie; rw [v]; exact ⟨b ▸ a, tk ▸ a', At, q, p ▸ MK.grow gr, A, O, F⟩
    rcases g with g | g | _
    · refine answered_round E T he hr short fresh hH live R (fun _ h => Option.some.inj h) nr A F .move _ (fun _ _ => hs ▸ trivial)
        (fun x q w' s' e' r' gr A O p tk b v _ F => stand x q w' s' e' r' gr A O p tk b v F) (fun x v z g' p l kp A' J hl LT m L FL hz RF => ?_)
        fun x v m b H en _ => ?_
      · obtain ⟨_, ⟨⟩, data, cm, hc, hsh⟩ := k1 v z kp
        refine answered_store E T he hr short fresh hH live C (hs ▸ trivial) hc hsh A' J hl LT FL hz RF id fun w' s' e' r' v _ tk C' la => ?_
        unfold StandTie; rw [v]
        exact ⟨tk ▸ a', At, C', la⟩
      · obtain ⟨⟨⟩, rfl⟩ := k2 v m b H en
        exact ⟨rfl, .inl ⟨nofun, rfl⟩⟩
    · exact O.elim
    · obtain ⟨⟨_, x⟩, ⟨rfl, A'⟩, ev⟩ := w.after_spec (R.ended st (slice y) (arr _ (u 0)) A) _
      erw [ev]
      exact answered_shut T he hr fresh nr (shut F).1 (fun _ => hs ▸ trivial) fun w' gr => stand x .ended w' s _ r gr A' trivial rfl rfl rfl rfl (.inr (shut F))
  · obtain ⟨a, a', At, g, A, O, F, R, D⟩ := S
    have stand (x q w' s' e' r') (A : At x q) (O : q.Open) (tk : e'.task = e.task) (v : e'.stands = .batch x) (on : r'.online = r.online)
        (F : Tracks X w' s' some c e' r' q) : StandTie k X w' s' Ready Signs c e' r' := by
      unfold StandTie; rw [v]; exact ⟨tk ▸ a, on.trans a', At, q, A, O, F, R, D⟩
    rcases g with g | g | _
    · refine answered_round E T he hr short fresh hH live R nofun nr A F .batch _ (fun _ h => h.elim)
        (fun x q w' s' e' r' _ A O _ tk _ v on F => stand x q w' s' e' r' A O tk v on F) (fun _ _ _ _ _ _ kp => kp.elim) fun x v m b H en _ => ?_
      rcases b with ⟨keep, p⟩ | z
      · obtain ⟨rfl, bt, ⟨⟩, rd⟩ := en
        exact ⟨rfl, .inr ⟨_, keep, p, bt, rfl, rfl, rfl, rd, a⟩⟩
      · obtain ⟨rfl, rfl⟩ := en
        exact ⟨rfl, .inl ⟨nofun, rfl⟩⟩
    · exact O.elim
    · obtain ⟨⟨_, x⟩, ⟨rfl, A'⟩, ev⟩ := w.after_spec (R.ended st (slice y) (arr _ (u 0)) A) _
      erw [ev]
      exact answered_shut T he hr fresh nr (shut F).1 False.elim fun w' gr => stand x .ended w' s _ r A' trivial rfl rfl rfl (.inr (shut F))
  · obtain ⟨-, At, C, f, A, F, v, h1, h2, h3⟩ := S
    exact answered_confirm E T he hr short fresh hH live C nr A F h1 h2 h3
  · obtain ⟨-, At, C, f, A, F, v, h1, h2, h3⟩ := S
    exact answered_confirm E T he hr short fresh hH live C nr A F h1 h2 h3
  · exact absurd hs (nr b)
  · obtain ⟨a, a', H, keep, p, g, A, O, F, e₀, h₀, bt, p', h1, h2, h3, h4, h5⟩ := S
    have R := E.online.rounds bt H keep p p' h2 h3 h4 h5
    have stand (x q w' s' e' r') (gr : Grown Ready (some c) w s w' s') (A : Signs H keep p x q) (O : q.Open) (tk : e'.task = e.task)
        (v : e'.stands = .signs b x) (on : r'.online = r.online) (F : Tracks X w' s' (fun _ => none) c e' r' q) : StandTie k X w' s' Ready Signs c e' r' := by
      obtain ⟨e₁, i1, bt', p'', i2, i3, i4, i5, i6⟩ := gr.ready b e₀ bt H keep p' h₀ h1 h2
      unfold StandTie; rw [v]
      exact ⟨tk ▸ a, on.trans a', H, keep, p, q, A, O, F, e₁, i1, bt', p'', i2, i3, i4.trans h3, i5.trans h4, i6.trans h5⟩
    obtain ⟨_, _, _, _, _⟩ := e₀
    cases h1
    rw [show w.sessions[b]? = _ from h₀]
    dsimp only
    rcases g with g | g | _
    · refine answered_round E T he hr short fresh hH live R nofun nr A F (.signs b) _ (fun _ h => h.elim)
        (fun x q w' s' e' r' gr A O _ tk _ v on F => stand x q w' s' e' r' gr A O tk v on F) (fun _ _ _ _ _ _ kp => kp.elim) fun x v m b H en _ => ?_
      rcases en with rfl | ⟨rfl, rfl⟩ <;> exact ⟨rfl, .inl ⟨fun _ _ => rfl, rfl⟩⟩
    · exact O.elim
    · obtain ⟨⟨_, x⟩, ⟨rfl, A'⟩, ev⟩ := w.after_spec (R.ended st (slice y) (arr _ (u 0)) A) _
      erw [ev]
      exact answered_shut T he hr fresh nr (shut F).1 False.elim fun w' gr => stand x .ended w' s _ r gr A' trivial rfl rfl rfl (.inr (shut F))
  · have := answered_shut (ch := ch) (u := u) T he hr fresh nr (S.resolve_left (by simp [live])).1 (st := .ended) nofun fun _ _ => S
    rwa [show w.put c e .ended = w from by unfold World.put; rw [← hs, set_same he]] at this
omit hH live fresh
/-- At a session that the relay has dropped, the call shows nothing. -/
theorem dropped_round (gone : r.dropped = true) (id : Bytes) : ∃ w', w.round X c e id y (arr _ (u 0)) = (none, w') ∧ Tied k X Ready Signs (n + 1) w' t s := by
  obtain ⟨p1, p2, p3, p4, S⟩ := T.sessions c e r he hr
  have put {st : Stands} (nr : ∀ b, e.stands ≠ .ready b) (mk : st.Making → e.stands.Making)
      (stand : Grown Ready (some c) w s (w.put c e st) s → StandTie k X (w.put c e st) s Ready Signs c { e with stands := st } r) :
      Tied k X Ready Signs (n + 1) (w.put c e st) t s := by
    have g : Grown Ready (some c) w s (w.put c e st) s := .put (.refl' _ _) T.well.names rfl rfl (List.prefix_refl _) he nr mk
    refine T.next g T.well T.whole T.count T.committees T.once (fun _ h => .inl h) (T.links.trans List.length_set.symm) (T.seen.trans List.length_set.symm)
      (fun a x z hx hz => ?_) (T.distinct_put he mk) T.lengths (fun _ h => .inl h) (T.started.imp fun _ _ h => h.grow g) (fun _ h => .inl h)
      (fun _ h => h) (fun _ h => h) (fun _ h => .inl h) (T.runs.trans (Nat.le_succ _)) T.led T.rings (T.met.trans (by omega))
    by_cases v : c = a
    · subst v; cases set_self he hx; cases hr.symm.trans hz; exact .inr ⟨p1, p2, p3, p4, stand g⟩
    · exact .inl ⟨fun z => v (Option.some.inj z), (List.getElem?_set_ne v).symm.trans hx, hz⟩
  have over' {δ : Type} {ready : δ → Option (MoulinMajority.OutputShares × MoulinMajority.ReadyBatch)} {g} (F : Tracks X w s ready c e r g) : g = .ended := by
    cases g
    exacts [(nomatch gone.symm.trans F.1), (nomatch gone.symm.trans F.1), rfl]
  unfold StandTie at S
  unfold World.round
  dsimp only
  revert S
  rcases hs : e.stands with st | st | st | ⟨st, i⟩ | ⟨st, i⟩ | b | ⟨b, st⟩ | _ <;> dsimp only <;> intro S
  · obtain ⟨a, At, g, MK, A, O, F⟩ := S
    have ⟨_, _, R, _⟩ := MK
    cases over' F
    obtain ⟨⟨_, x⟩, ⟨rfl, A'⟩, ev⟩ := w.after_spec (R.ended st (slice y) (arr _ (u 0)) A) _
    exact ⟨_, ev, put (by simp [hs]) (fun _ => hs ▸ trivial) fun gr => ⟨a, At, _, MK.grow gr, A', trivial, .inl gone⟩⟩
  · obtain ⟨a, a', At, g, MK, A, O, F⟩ := S
    have ⟨_, _, R, _⟩ := MK
    cases over' F
    obtain ⟨⟨_, x⟩, ⟨rfl, A'⟩, ev⟩ := w.after_spec (R.ended st (slice y) (arr _ (u 0)) A) _
    exact ⟨_, ev, put (by simp [hs]) (fun _ => hs ▸ trivial) fun gr => ⟨a, a', At, _, MK.grow gr, A', trivial, .inl gone⟩⟩
  · obtain ⟨a, a', At, g, A, O, F, R, D⟩ := S
    cases over' F
    obtain ⟨⟨_, x⟩, ⟨rfl, A'⟩, ev⟩ := w.after_spec (R.ended st (slice y) (arr _ (u 0)) A) _
    exact ⟨_, ev, put (by simp [hs]) False.elim fun _ => ⟨a, a', At, _, A', trivial, .inl gone, R, D⟩⟩
  · obtain ⟨-, _, -, _, -, F, -⟩ := S; exact nomatch over' F
  · obtain ⟨-, _, -, _, -, F, -⟩ := S; exact nomatch over' F
  · exact ⟨w, rfl, T.more⟩
  · obtain ⟨a, a', H, keep, p, g, A, O, F, e₀, h₀, bt, p', h1, h2, h3, h4, h5⟩ := S
    cases over' F
    obtain ⟨⟨_, x⟩, ⟨rfl, A'⟩, ev⟩ := w.after_spec ((E.online.rounds bt H keep p p' h2 h3 h4 h5).ended st (slice y) (arr _ (u 0)) A) _
    obtain ⟨_, _, _, _, _⟩ := e₀
    cases h1
    rw [show w.sessions[b]? = _ from h₀]
    refine ⟨_, ev, put (by simp [hs]) False.elim fun gr => ?_⟩
    obtain ⟨e₁, i1, bt', p'', i2, i3, i4, i5, i6⟩ := gr.ready b _ bt H keep p' h₀ rfl h2
    exact ⟨a, a', H, keep, p, _, A', trivial, .inl gone, e₁, i1, bt', p'', i2, i3, i4.trans h3, i5.trans h4, i6.trans h5⟩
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
    obtain ⟨-, -, _, _, _, l, -, -, -, -, L, -, n3⟩ := S
    exact nomatch h.symm.trans (L.id (by omega))
  cases gone : r.dropped
  swap
  · rw [held fun r' h c => c.2 (by cases hr.symm.trans h; exact gone)]
    split
    · have := T.ends he hr (nr ‹_ ∧ _›.1) (d := r.dropped) T.well (.refl' _ _) rfl rfl rfl rfl rfl rfl (.inl gone)
      rw [set_same hr] at this
      exact ⟨rfl, this⟩
    · obtain ⟨w', a, b⟩ := dropped_round (u := u) (y := y) E T he hr short gone (idBy X r y)
      rw [a]; exact ⟨rfl, b⟩
  rw [relay_reply hr ⟨short, by simp [gone]⟩]
  by_cases no : e.id = none ∧ ∃ e' ∈ w.sessions, e'.party = e.party ∧ e'.id = some (idBy X r y)
  · rw [if_pos no, if_pos ⟨p3.trans no.1, twin.1 no.2⟩]
    exact ⟨rfl, T.ends he hr (nr no.1) T.well (.refl' _ _) rfl rfl rfl rfl rfl rfl (.inl rfl)⟩
  rw [if_neg no, if_neg (c := r.id = none ∧ ∃ e' ∈ t.2, e'.party = r.party ∧ e'.id = some (idBy X r y)) fun c => no ⟨p3.symm.trans c.1, twin.2 c.2⟩]
  by_cases rd : ∃ b, e.stands = .ready b
  · obtain ⟨b, v⟩ := rd
    unfold StandTie at S; rw [v] at S
    obtain ⟨-, -, _, _, _, _, -, -, C, -⟩ := S
    have q : w.round X c e (idBy X r y) y (arr _ (u 0)) = (none, w) := by unfold World.round; rw [v]
    rw [q, wire_closed_reply k X ch (hedged s 3).1.1 _ _ C]
    have o : relayShows r (servedBy X r (idBy X r y) y) none = none := by simp [relayShows]
    have z : seenBy X r y none = r := by unfold seenBy; dsimp only; rw [o]; rfl
    dsimp only
    rw [o, z, set_same hr]
    exact ⟨rfl, (T.hedged 3).more⟩
  · exact answered_live (ch := ch) E (T.hedged 3) he hr short (fun v x hx a b => no ⟨v, x, hx, a, b⟩) (host_line T _ 3 0) gone fun b v => rd ⟨b, v⟩
end Refine.Moulin
