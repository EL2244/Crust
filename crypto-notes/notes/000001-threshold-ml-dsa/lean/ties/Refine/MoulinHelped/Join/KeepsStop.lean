import Refine.MoulinHelped.Join.KeepsFrame
import Refine.MoulinHelped.Join.Moves
import Refine.MoulinHelped.Join.MovesStart
open Refine.Helped.Cored MoulinHelped
/-! # A request to end a session keeps the tie -/
noncomputable section
namespace Refine.Helped
open Rust hiding le
open Classical Finset Shared.Games Moulin.Proof Common Aeneas.Std moulin_majority
variable {G : Setup} {k : Kit G} {X : Tables} {Ready : moulin_helped.deposit.Ready → Here G → OutputShares → ReadyBatch → Prop}
  {Signs : Phases G} {M n : ℕ} {w : World G} {t : Count × List (Seen G)}
  {s : OnState G} {ch : Pick} {u : Fin 2 → Fin 64 → Fin 256}

/-- A line that gives the calls of a round their seeds, as the game's state does. -/
def lineOf (k : Kit G) (w : World G) (j : Party G) (calls : ℕ) (u : Fin 2 → Fin 64 → Fin 256) : Line :=
  ⟨⟨w.seeds (k.host j), calls, fun n => (List.ofFn u)[n]!⟩, none, none⟩
theorem host_line (T : Tied k X Ready Signs n w t s) (j : Party G) (m i : ℕ) :
    HostIs k (lineOf k w j m u).host j ((hedged s m).1.2.2, (hedged s m).2) ⟨List.ofFn u, i⟩ :=
  ⟨congrFun T.seeds.symm _, rfl, fun _ _ => rfl⟩
theorem set_self {α : Type} {l : List α} {c : ℕ} {a b x : α} (h : l[c]? = some a) (e : (l.set c b)[c]? = some x) : x = b := by
  rw [List.getElem?_set_self (List.getElem?_eq_some_iff.1 h).1] at e; exact (Option.some.inj e).symm
/-- Session c takes a state that is no ready batch, and keeps its identifier. -/
theorem Grown.put {o s'} {ts : List (Seen G)} {c : ℕ} {e : Session G} {st : Stands} (F : Framed o s s') (N : NamesIn s) (r1 : s'.1.1.stored = s.1.1.stored)
    (r2 : s'.1.2.2.2.stored = s.1.2.2.2.stored) (passed : s.1.2.2.1.committed <+: s'.1.2.2.1.committed) (he : w.sessions[c]? = some e)
    (nr : ∀ b, e.stands ≠ .ready b) (mk : st.Making → e.stands.Making) (side : s'.1.2.2.2.fast = s.1.2.2.2.fast) :
    Grown Ready Signs ts o w s (w.put c e st) s' := by
  refine ⟨F, N, rfl, fun _ h => h, by unfold rows; rewrite [r1, r2]; exact fun _ h => h, passed, ⟨[], r2, nofun, Nat.zero_le _⟩,
    fun b e' bt _ a d => ⟨e', ?_, bt, d, id, fun _ _ p h => ⟨p, h, rfl, rfl, rfl⟩⟩, fun e' h i a => ?_, fun e' h m i a => .inl ?_,
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ => side ▸ ⟨rfl, rfl⟩, fun _ h => .inl h⟩
  · refine (List.getElem?_set_ne fun u => ?_).trans a
    subst u; cases he.symm.trans a; exact nr _ d
  · obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 h
    by_cases u : c = j
    · subst u; cases he.symm.trans hj
      exact ⟨_, List.mem_of_getElem? (List.getElem?_set_self (List.getElem?_eq_some_iff.1 he).1), rfl, a⟩
    · exact ⟨e', List.mem_of_getElem? ((List.getElem?_set_ne u).trans hj), rfl, a⟩
  · rcases List.mem_or_eq_of_mem_set h with h | rfl
    exacts [⟨e', h, rfl, a, m⟩, ⟨e, List.mem_of_getElem? he, rfl, a, mk m⟩]
theorem Tied.distinct_put (T : Tied k X Ready Signs n w t s) {c : ℕ} {e : Session G} {st : Stands} (he : w.sessions[c]? = some e)
    (mk : st.Making → e.stands.Making) : ∀ (a a' : ℕ) x x', (w.put c e st).sessions[a]? = some x → (w.put c e st).sessions[a']? = some x' →
      x.stands.Making → x'.party = x.party → x'.id = x.id → x.id ≠ none → a' = a := by
  have old (a : ℕ) (x) (h : (w.put c e st).sessions[a]? = some x) :
      ∃ y, w.sessions[a]? = some y ∧ y.party = x.party ∧ y.id = x.id ∧ (x.stands.Making → y.stands.Making) := by
    by_cases u : c = a
    · subst u; cases set_self he h; exact ⟨e, he, rfl, rfl, mk⟩
    · exact ⟨x, (List.getElem?_set_ne u).symm.trans h, rfl, rfl, id⟩
  intro a a' x x' h h' m p i ne
  obtain ⟨y, b1, b2, b3, b4⟩ := old a x h
  obtain ⟨y', d1, d2, d3, -⟩ := old a' x' h'
  exact T.distinct a a' y y' b1 d1 (b4 m) (d2.trans (p.trans b2.symm)) (d3.trans (i.trans b3.symm)) (b3 ▸ ne)
/-- Session c ends while the game's link c is closed, or the relay has dropped it. -/
theorem Tied.ends (T : Tied k X Ready Signs n w t s) {s' : OnState G} {c : ℕ} {e : Session G} {r : Seen G} (he : w.sessions[c]? = some e)
    (hr : t.2[c]? = some r) (nr : ∀ b, e.stands ≠ .ready b) {d : Bool} (W : Well k X s') (F : Framed (some c) s s')
    (len : s'.1.1.links.length = s.1.1.links.length) (r1 : s'.1.1.stored = s.1.1.stored) (z : s'.1.2.2.2 = s.1.2.2.2)
    (passed : s'.1.2.2.1.committed = s.1.2.2.1.committed) (seated : indexed s'.1.2.2.1 = indexed s.1.2.2.1) (rings : s'.2.2 = s.2.2)
    (shut : d = true ∨ ShutAt c s'.1.1 ∧ Unkept c s') (off : r.online = true → d = true) :
    Tied k X Ready Signs (n + 1) (w.put c e .ended) (t.1, t.2.set c { r with dropped := d }) s' := by
  have g : Grown Ready Signs t.2 (some c) w s (w.put c e .ended) s' := .put F T.well.names r1 (by rw [z]) (by rw [passed]) he nr nofun (by rw [z])
  obtain ⟨h1, h2, h3, h4, -⟩ := T.sessions c e r he hr
  have cnt (P : Party G → MoulinHelped.Task G → Bool) : s'.1.2.2.1.runs.countP (fun a => P a.party a.transcript.task) = s.1.2.2.1.runs.countP fun a => P a.party a.transcript.task := by
    simpa [indexed, List.countP_map, Function.comp_def] using congrArg (List.countP fun y => P y.1 y.2) seated
  refine T.next g W T.whole T.count ((F.wire rfl).2.1.trans T.committees) T.once (fun _ h => .inl h) (len.trans (T.links.trans List.length_set.symm))
    (List.length_set.trans (T.seen.trans List.length_set.symm)) (fun a x y hx hy => ?_) (T.distinct_put he nofun) (by rw [r1, z]; exact T.lengths)
    (fun x h => .inl (by unfold rows at h ⊢; rwa [r1, z] at h)) (z ▸ T.started.imp fun _ _ h => h.grow g) (fun τ h => .inl (z ▸ h))
    (fun _ h => h) (by rewrite [z]; exact fun _ h => h) (fun _ h => .inl h)
    (((by simpa [indexed] using congrArg List.length seated : s'.1.2.2.1.runs.length = _).le.trans T.runs).trans (Nat.le_succ _))
    ((cnt fun j t => decide (t.IsLeader j ∧ t.cap.1 = 0)).le.trans T.led) (rings ▸ T.rings) (z ▸ T.met.trans (by omega))
    (T.extra.put he hr rfl rfl off ⟨rfl, rfl, rfl⟩ nofun fun _ h => .inl (z ▸ h))
  by_cases u : c = a
  · subst u; cases set_self he hx; cases set_self hr hy
    exact .inr ⟨h1, h2, h3, h4, shut⟩
  · exact .inl ⟨fun v => u (Option.some.inj v), (List.getElem?_set_ne u).symm.trans hx, (List.getElem?_set_ne u).symm.trans hy⟩
theorem set_same {α : Type} {l : List α} {c : ℕ} {a : α} (h : l[c]? = some a) : l.set c a = l := by
  obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.1 h; exact List.set_getElem_self lt
/-- A paused session of key generation, resharing or an online phase ends in silence. -/
theorem stop_over {δ : Type} {ready : δ → Option (OutputShares × ReadyBatch × Bytes)} {c p} (hX : Fits k X) (hL : Joined k.K ready s c p)
    (h : p.H.l.task.attempts = 0 ∨ p.H.l.attempts ≠ 0) (f : Feed) : (wireAt k X ch (.abort c) s.1.1 (s.1.2.2, s.2) f).1 = none := by
  rcases hL with ⟨_, _, m, -⟩ | ⟨_, _, _, _, m, -⟩ | ⟨_, _, hh, m, -⟩ | ⟨rfl, _, -, m⟩
  rotate_right
  · exact brief_stop k X ch m f
  · have := stop_early' k X ch hX m ⟨0, 0, 0⟩ none f
    obtain ⟨l, _, _, _, lock, -, hS, -, -, -, -, -, hP, -, -, -, -, -, z, -⟩ := m
    rwa [stop_next k X hP _ rfl, if_neg fun c => h.elim c.1 fun u => u (hS.attempts ▸ z)] at this
  · exact (stop_late' k X ch m ⟨0, 0, 0⟩ none f).2
  · have := stop_early_helper k X ch hX m ⟨0, 0, 0⟩ none f
    obtain ⟨l, _, _, _, lock, -, hS, -, -, -, -, -, hP, -, -, -, -, -, z, -⟩ := m
    rwa [stop_next k X hP _ rfl, if_neg fun c => h.elim c.1 fun u => u (hS.attempts ▸ z)] at this
theorem TaskTie.keying {e : Session G} {l} (h : TaskTie w s e l) (hk : Keying e.task) : l.task.attempts = 0 := by
  have := h.2
  revert this
  cases e.base
  · rintro ⟨a, -⟩; rw [a]; rfl
  · rintro ⟨_, -, ⟨_, _, a, -⟩ | ⟨_, _, -, -, a, -⟩⟩
    exacts [a ▸ rfl, absurd hk a]
theorem StandTie.keying {c e r} (h : StandTie k X w s Ready Signs c e r) {l} (a : TaskTie w s e l) (b : e.base = none) : Keying e.task := by
  have := a.2; rw [b] at this; exact .inl this.2

theorem tied_stop (E : Env k X Ready Signs M) (T : Tied k X Ready Signs n w t s) (c) : Kept' k X Ready Signs n w t s ch u (.stop c) := by
  unfold Kept'
  show (w.stop X c).1 = _ ∧ Tied k X Ready Signs (n + 1) (w.stop X c).2 _ _
  have sent (h : t.2[c]?.any (·.dropped) = false) : relayAt k X ch (.stop c) t s ⟨List.ofFn u, 0⟩ =
      (let g := wireAt k X ch (.abort c) s.1.1 (s.1.2.2, s.2) ⟨List.ofFn u, 0⟩
       ((g.1, t.1, t.2.modify c fun e => { e with dropped := e.online }), joined g.2.1, g.2.2)) := by
    unfold relayAt; obtain ⟨a, b⟩ := t; simp only [relayed] at h ⊢; rw [if_neg (by simp [h])]; rfl
  have modified {r} (hr : t.2[c]? = some r) : t.2.modify c (fun e => { e with dropped := e.online }) = t.2.set c { r with dropped := r.online } := by
    refine List.ext_getElem? fun i => ?_
    by_cases v : c = i
    · subst v; rw [List.getElem?_modify_eq, List.getElem?_set_self', hr]; rfl
    · rw [List.getElem?_modify_ne _ _ v, List.getElem?_set_ne v]
  have quiet (h : ShutAt c s.1.1) (off : ∀ r, t.2[c]? = some r → r.dropped = false → r.online = false) : relayAt k X ch (.stop c) t s ⟨List.ofFn u, 0⟩ = ((none, t), s, ⟨List.ofFn u, 0⟩) := by
    cases d : t.2[c]?.any (·.dropped)
    · have same : t.2.modify c (fun e => { e with dropped := e.online }) = t.2 := by
        rcases hr : t.2[c]? with _ | r
        · exact List.modify_eq_self (List.getElem?_eq_none_iff.1 hr)
        · have d' : r.dropped = false := by simpa [hr] using d
          rw [modified hr, show ({ r with dropped := r.online } : Seen G) = r by have := off r hr d'; cases r; simp_all]; exact set_same hr
      rw [sent d, wire_closed_stop k X ch _ _ _ h, same]; rfl
    · unfold relayAt; obtain ⟨a, b⟩ := t; simp only [relayed] at d ⊢; rw [if_pos d]; rfl
  unfold World.stop
  rcases he : w.sessions[c]? with _ | e
  · rw [quiet (fun l h => absurd (List.getElem?_eq_some_iff.1 h).1 (by rw [T.links]; exact not_lt.2 (List.getElem?_eq_none_iff.1 he)))
      fun r h => absurd (List.getElem?_eq_some_iff.1 h).1 (by rw [T.seen]; exact not_lt.2 (List.getElem?_eq_none_iff.1 he))]
    exact ⟨rfl, T.more⟩
  obtain ⟨r, hr⟩ : ∃ r, t.2[c]? = some r := ⟨_, List.getElem?_eq_getElem (T.seen ▸ (List.getElem?_eq_some_iff.1 he).1)⟩
  obtain ⟨-, -, -, -, S⟩ := T.sessions c e r he hr
  have P := T.extra.placed c e r he hr
  -- the end of a session that is closed or dropped
  have gone (nr : ∀ b, e.stands ≠ .ready b) (h : r.dropped = true ∨ ShutAt c s.1.1 ∧ Unkept c s) (off : r.online = true → r.dropped = true) :
      none = (relayAt k X ch (.stop c) t s ⟨List.ofFn u, 0⟩).1.1 ∧ Tied k X Ready Signs (n + 1) (w.put c e .ended)
        (relayAt k X ch (.stop c) t s ⟨List.ofFn u, 0⟩).1.2 (relayAt k X ch (.stop c) t s ⟨List.ofFn u, 0⟩).2.1 := by
    have e0 : relayAt k X ch (.stop c) t s ⟨List.ofFn u, 0⟩ = ((none, t), s, ⟨List.ofFn u, 0⟩) := by
      rcases h with h | h
      · unfold relayAt; obtain ⟨a, b⟩ := t; simp only [relayed] at hr ⊢; rw [if_pos (by simp [hr, h])]; rfl
      · exact quiet h.1 fun r' h' d => by cases hr.symm.trans h'; exact Bool.eq_false_iff.2 fun o => nomatch d.symm.trans (off o)
    rw [e0]
    have := T.ends he hr nr (d := r.dropped) T.well (.refl' _ _) rfl rfl rfl rfl rfl rfl h off
    rw [set_same hr] at this
    exact ⟨rfl, this⟩
  -- the end of a session that waits
  have live (nr : ∀ b, e.stands ≠ .ready b) (d : r.dropped = false) (U : Unkept c s) :
      (relayAt k X ch (.stop c) t s ⟨List.ofFn u, 0⟩).1.1 = (wireAt k X ch (.abort c) s.1.1 (s.1.2.2, s.2) ⟨List.ofFn u, 0⟩).1 ∧
      Tied k X Ready Signs (n + 1) (w.put c e .ended)
        (relayAt k X ch (.stop c) t s ⟨List.ofFn u, 0⟩).1.2 (relayAt k X ch (.stop c) t s ⟨List.ofFn u, 0⟩).2.1 := by
    rw [sent (by simp [hr, d]), modified hr]
    obtain ⟨a1, a2, -, a4, a5, -⟩ := wire_stop_state k X ch (s := s) c ⟨List.ofFn u, 0⟩
    obtain ⟨W, F, -⟩ := T.well.move (ch := ch) (.abort c) nofun ⟨List.ofFn u, 0⟩ _ rfl (congrArg (·.barred) a1) (congrArg (·.pk) a1)
      (congrArg (·.1.pk) a5)
    have lk (l) (h : (wireAt k X ch (.abort c) s.1.1 (s.1.2.2, s.2) ⟨List.ofFn u, 0⟩).2.1.1.links[c]? = some l) :
        ∃ l₀, s.1.1.links[c]? = some l₀ ∧ l = { l₀ with isOpen := false } := by
      rw [a1] at h
      simp only [List.getElem?_modify_eq, Option.map_eq_map, Option.map_eq_some_iff] at h
      obtain ⟨l₀, a, b⟩ := h
      exact ⟨l₀, a, b.symm⟩
    have := T.ends he hr nr (d := r.online) W F (by show (wireAt k X ch (.abort c) _ _ _).2.1.1.links.length = _; rw [a1]; simp)
      (congrArg (·.stored) a1) a2 a4 (stop_indexed c _ _ _) (congrArg (·.2) a5) (.inr ⟨fun l h => by obtain ⟨_, -, rfl⟩ := lk l h; rfl,
        fun l i a h v z => by obtain ⟨l₀, h₀, rfl⟩ := lk l h; exact U l₀ i a h₀ v (a2 ▸ z)⟩) id
    exact ⟨rfl, this⟩
  have plain {δ : Type} {ready : δ → Option (OutputShares × ReadyBatch × Bytes)} {g} (nr : ∀ b, e.stands ≠ .ready b) (F : Tracks X w s ready c e r g)
      (h : ∀ l, LinkTie w s e r l → l.task.attempts = 0 ∨ l.attempts ≠ 0) (off : g = .ended → r.online = true → r.dropped = true) :
      none = (relayAt k X ch (.stop c) t s ⟨List.ofFn u, 0⟩).1.1 ∧ Tied k X Ready Signs (n + 1) (w.put c e .ended)
        (relayAt k X ch (.stop c) t s ⟨List.ofFn u, 0⟩).1.2 (relayAt k X ch (.stop c) t s ⟨List.ofFn u, 0⟩).2.1 := by
    have go {f} (F : Tracks X w s ready c e r (.waits f)) : none = (relayAt k X ch (.stop c) t s ⟨List.ofFn u, 0⟩).1.1 ∧
        Tied k X Ready Signs (n + 1) (w.put c e .ended) (relayAt k X ch (.stop c) t s ⟨List.ofFn u, 0⟩).1.2
          (relayAt k X ch (.stop c) t s ⟨List.ofFn u, 0⟩).2.1 := by
      obtain ⟨d, p, l, -, J, U, hl, L, -⟩ := F
      rw [E.kem] at J
      obtain ⟨l', hl', hS, -⟩ := J.link
      cases hl.symm.trans hl'
      obtain ⟨a, b⟩ := live nr d U
      exact ⟨((stop_over ⟨E.kem⟩ J (hS.t ▸ hS.attempts ▸ h l L) _).symm.trans a.symm), b⟩
    cases g
    exacts [go F, go F, gone nr F (off rfl)]
  have wave {σ : Type} {At : Here G → OutputShares → ReadyBatch → σ → Stage G (Last Bool) → Prop} {b st} (nr : ∀ b, e.stands ≠ .ready b) (on : r.online = true)
      (S : PhaseTie X w s Ready Signs At c e r b st) : none = (relayAt k X ch (.stop c) t s ⟨List.ofFn u, 0⟩).1.1 ∧ Tied k X Ready Signs (n + 1) (w.put c e .ended)
        (relayAt k X ch (.stop c) t s ⟨List.ofFn u, 0⟩).1.2 (relayAt k X ch (.stop c) t s ⟨List.ofFn u, 0⟩).2.1 := by
    obtain ⟨-, -, _, -, _, -, ⟨d, -⟩ | ⟨_, _, _, _, _, -, -, -, -, -, F, -⟩⟩ := S
    exacts [gone nr (.inl d) fun _ => d, plain nr F (fun l L => .inr (L.online.1 on)) nofun]
  unfold StandTie at S
  unfold Placed at P
  dsimp only
  revert S P
  rcases hs : e.stands with st | st | st | ⟨st, i⟩ | ⟨st, i⟩ | b | ⟨b, st⟩ | ⟨b, st⟩ | _ <;> dsimp only <;> intro S P
  · obtain ⟨a, _, _, -, -, -, F⟩ := S
    exact plain (by simp [hs]) F (fun l L => .inl (L.task.keying (by have := L.task.2; rw [a] at this; exact .inl this.2))) fun _ o => nomatch P.1.symm.trans o
  · obtain ⟨-, a, _, _, -, -, -, F⟩ := S
    exact plain (by simp [hs]) F (fun l L => .inl (L.task.keying a)) fun _ o => nomatch P.1.symm.trans o
  · obtain ⟨-, -, At, g, A, O, F, -, D1, D2⟩ := S
    rcases g with f | f | _
    · obtain ⟨d, p, l, rfl, J, U, -⟩ := F
      obtain ⟨v, hv, ev⟩ := w.after_spec (D1 st _ ⟨⟨0, 3, 0⟩, none, none⟩ A ⟨rfl, rfl, nofun, rfl, nofun⟩)
        fun m => (m.map (bytes ·.val), w.put c e .ended)
      rw [E.kem] at J
      obtain ⟨h, L, e1, e2, e3⟩ := J.stop k X ch ⟨E.kem⟩ ⟨0, 3, 0⟩ none ⟨List.ofFn u, 0⟩
      obtain ⟨a, b⟩ := live (by simp [hs]) d U
      rw [ev, a]
      rw [e1] at hv
      refine ⟨?_, b⟩
      rcases e2 with rfl | rfl
      · obtain ⟨m, m1, m2⟩ := e3
        exact (Option.some.inj (hv.1.symm.trans m1)).trans m2.symm
      · rw [show v = none from hv]; exact e3.symm
    · exact O.elim
    · obtain ⟨v, rfl, ev⟩ := w.after_spec (D2 st A) fun m => (m.map (bytes ·.val), w.put c e .ended)
      rw [ev]
      exact gone (by simp [hs]) F fun o => nomatch P.1.symm.trans o
  · obtain ⟨a, _, -, _, -, F, -⟩ := S
    exact plain (by simp [hs]) F (fun l L => .inl (L.task.keying a)) fun _ o => nomatch P.1.symm.trans o
  · obtain ⟨a, _, -, _, -, F, -⟩ := S
    exact plain (by simp [hs]) F (fun l L => .inl (L.task.keying a)) fun _ o => nomatch P.1.symm.trans o
  · obtain ⟨-, -, ⟨d, -⟩ | ⟨-, _, _, _, _, -, -, C, -⟩⟩ := S
    · unfold relayAt; obtain ⟨a, b⟩ := t; simp only [relayed] at hr ⊢; rw [if_pos (by simp [hr, d])]; exact ⟨rfl, T.more⟩
    · rw [quiet C fun r' h' _ => by cases hr.symm.trans h'; exact P.1]; exact ⟨rfl, T.more⟩
  · exact wave (by simp [hs]) P.1 S
  · exact wave (by simp [hs]) P.1 S
  · exact gone (by simp [hs]) S P
end Refine.Helped
