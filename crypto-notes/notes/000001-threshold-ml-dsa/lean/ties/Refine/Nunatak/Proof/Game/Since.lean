import Refine.Nunatak.Proof.Game.Step
/-! # Since, step by step -/
noncomputable section
namespace Refine.Nunatak.Code
open Common _root_.Nunatak _root_.Nunatak.Protocol Wire Classical Function
open nunatak (Abort)

variable {c : Corruption} {t : ℕ} {K : Keys} {p : Party} {A : Prop} {msg : Bytes} {S : ℕ → Signer → Prop} {N₀ N N' : Notes}
  {st₀ st st' : MState}

theorem Grows.trans {n₀ n n' : Note} (h : Grows n₀ n) (h' : Grows n n') : Grows n₀ n' :=
  ⟨h'.batches.trans h.batches, h'.attempts.trans h.attempts, fun t x => h'.used t (h.used t x),
    fun t x => h'.spent t (h.spent t x), h'.ids.trans h.ids⟩
theorem Grows.refl (n : Note) : Grows n n := ⟨rfl, rfl, fun _ => id, fun _ => id, rfl⟩
theorem Grows.length {n₀ n : Note} (h : Grows n₀ n) : n.attempts.length = n₀.attempts.length := by
  simpa using congrArg List.length h.attempts
theorem Grows.get {n₀ n : Note} (h : Grows n₀ n) (t : ℕ) :
    n.attempts[t]!.batch = n₀.attempts[t]!.batch ∧ n.attempts[t]!.number = n₀.attempts[t]!.number ∧
      n.attempts[t]!.nonce = n₀.attempts[t]!.nonce := by
  have e := congrArg (·[t]?) h.attempts
  simp only [List.getElem?_map] at e
  simp only [List.getElem!_eq_getElem?_getD]
  cases x : n.attempts[t]? <;> cases y : n₀.attempts[t]? <;> rw [x, y] at e <;> simp at e
  · exact ⟨rfl, rfl, rfl⟩
  · simp only [Option.getD_some]
    exact e
theorem Grows.id {n₀ n : Note} (h : Grows n₀ n) (t : ℕ) : n.id t = n₀.id t := by
  simp only [Note.id, h.batches, (h.get t).1, (h.get t).2.1]
theorem Grows.roles {n₀ n : Note} (h : Grows n₀ n) (t : ℕ) : n.roles t = n₀.roles t := by
  simp only [Note.roles, h.batches, (h.get t).1]
theorem Grows.nonce {n₀ n : Note} (h : Grows n₀ n) (t : ℕ) : n.attempts[t]!.nonce = n₀.attempts[t]!.nonce := (h.get t).2.2
theorem Taken.grow {n₀ n n' : Note} (h : Taken n₀ n t) (g : Grows n n') : Taken n₀ n' t :=
  ⟨h.1, h.2.1, g.used t h.2.2⟩
theorem Taken.back {n₀ n n' : Note} (h : Taken n n' t) (g : Grows n₀ n) : Taken n₀ n' t := by
  refine ⟨g.length ▸ h.1, ?_, h.2.2⟩
  cases x : n₀.attempts[t]!.used
  · rfl
  · have := g.used t x; rw [h.2.1] at this; cases this
theorem Marked.grow {j i} (h : Marked p A S N₀ st₀ N j i) (g : Grows (N.party p) (N'.party p)) : Marked p A S N₀ st₀ N' j i :=
  h.imp id fun ⟨a, b, t, l, e, f, s⟩ => ⟨a, b, t, l, e, f.imp id fun x => x.grow g, g.spent t s⟩

/-- **One step of a call.** The notes of p grow, those of others stay, the model moves on and p's steps touch only p's marks on
records that p holds; the new MACs are entries, and the new log is logged. -/
theorem Since.step (h : Since c K p A msg S N₀ st₀ N st)
    (others : ∀ p' ≠ p, N'.party p' = N.party p' ∧ N'.approvals p' = N.approvals p')
    (names : N'.names = N.names ∧ N'.link = N.link) (grows : Grows (N.party p) (N'.party p)) (frame : Frame p st st')
    (moves : Moves st st')
    (took : ∀ j : ℕ, ∀ r ∈ st'.attempts[j]?, ∀ i m, r.batch.roles (roleOf i) = p → r.message i = some m →
      (∃ r₀ ∈ st.attempts[j]?, r₀.message i = some m) ∨
        A ∧ m = msg ∧ ∃ t, N.names.attempt ((N.party p).id t) = j ∧ Taken (N.party p) (N'.party p) t)
    (flying : ∀ t, Flying (N'.party p) t → Flying (N.party p) t ∨ A ∧ Taken (N.party p) (N'.party p) t)
    (unheld : (∀ a : ℕ, ∀ k ∈ st.nonces[a]?, (∀ m ∈ (N.party p).nonces, N.names.nonce m.id ≠ a) → st'.nonces[a]? = some k) ∧
      ∀ j : ℕ, ∀ r ∈ st.attempts[j]?, (∀ t < (N.party p).attempts.length, N.names.attempt ((N.party p).id t) ≠ j) →
        st'.attempts[j]? = some r)
    (sealed : ∀ e ∈ N'.sealed, e ∈ N.sealed ∨ Entry N.names st' e)
    (shaped : ∀ z ∈ (N'.party p).session, z.msg.length < 2 ^ 30 ∧ ∀ u ∈ z.steps, ∀ t ∈ u.attempt,
      Shaped ((N'.party p).id t) z.msg u)
    {more : Log} (log : st'.log = more ++ st.log) (new : Logged c K (Marked p A S N₀ st₀ N') { st' with log := more }) :
    Since c K p A msg S N₀ st₀ N' st' := by
  have ids (t : ℕ) : (N.party p).id t = (N₀.party p).id t := h.grows.id t
  have nn : N.names = N₀.names := h.names.1
  refine ⟨fun p' d => ⟨(others p' d).1.trans (h.others p' d).1, (others p' d).2.trans (h.others p' d).2⟩,
    ⟨names.1.trans h.names.1, names.2.trans h.names.2⟩, h.grows.trans grows, h.frame.trans frame, ?_, ?_, ?_, ?_⟩
  · intro j r hr i m role e
    rcases took j r hr i m role e with ⟨r₀, h₀, e₀⟩ | ⟨a, b, t, x, y⟩
    · obtain ⟨r₁, e₁, same, -⟩ := frame.attempts j r₀ h₀
      obtain rfl : r₁ = r := Option.some.inj (e₁.symm.trans hr)
      rcases h.took j r₀ h₀ i m (by rw [← same.1]; exact role) e₀ with u | ⟨a, b, t, x, y⟩
      · exact .inl u
      · exact .inr ⟨a, b, t, x, y.grow grows⟩
    · exact .inr ⟨a, b, t, by rw [← ids, ← nn]; exact x, y.back h.grows⟩
  · intro t x
    rcases flying t x with u | ⟨a, y⟩
    · rcases h.flying t u with v | ⟨a, w⟩
      · exact .inl v
      · exact .inr ⟨a, w.grow grows⟩
    · exact .inr ⟨a, y.back h.grows⟩
  · refine ⟨fun a k hk o => unheld.1 a k (h.unheld.1 a k hk o) fun m hm => ?_, fun j r hr o =>
      unheld.2 j r (h.unheld.2 j r hr o) fun t l => ?_⟩
    · have : m.id ∈ (N₀.party p).nonces.map (·.id) := h.grows.ids ▸ List.mem_map_of_mem hm
      obtain ⟨m₀, h₀, e₀⟩ := List.mem_map.1 this
      rw [nn, ← e₀]; exact o m₀ h₀
    · rw [nn, ids]; exact o t (h.grows.length ▸ l)
  · obtain ⟨L₁, L₂, L₃, L₄⟩ := h.links
    refine ⟨names.1 ▸ L₁, fun e he => ?_, fun p' z hz => ?_, L₄.moves moves (fun _ _ x => x.grow grows) log new⟩
    · rw [names.1]
      rcases sealed e he with x | x
      exacts [(L₂ e x).moves moves, x]
    · by_cases d : p' = p
      · subst d; exact shaped z hz
      · rw [(others p' d).1] at hz ⊢; exact L₃ p' z hz

/-- The end of p's session. -/
theorem Grows.finish (n : Note) : Grows n n.finish := by
  refine ⟨finish_batches n, by rw [finish_attempts], fun t x => by rw [finish_attempts]; exact x, fun t x => ?_, finish_ids n⟩
  simp only [Note.spent, finish_attempts, finish_nonces] at x ⊢
  cases e : n.nonces[n.attempts[t]!.nonce]? with
  | none => rfl
  | some m => rw [e] at x; simp only [Option.map_some, Option.elim] at x ⊢; split <;> simp [NonceNote.dropped, x]
theorem endBy_self {k : NRec} (h : ∀ i, k.roles (roleOf i) = p → k.live i = none) : k.endBy p = k := by
  cases k with
  | mk roles X g live spent =>
    simp only [NonceRec.endBy, Protocol.NonceRec.mk.injEq, true_and]
    refine ⟨funext fun i => ?_, funext fun i => ?_⟩ <;> by_cases e : roles (roleOf i) = p
    · rw [if_pos e]; exact (h i e).symm
    · rw [if_neg e]
    · rw [if_neg (fun x => x.2 (h i e))]
    · rw [if_neg (by simp [e])]
theorem Since.endSession (h : Since c K p A msg S N₀ st₀ N st) (s : Sound p (N.party p) N.names st) :
    Since c K p A msg S N₀ st₀ (N.upd p Note.finish) (st.endSession p) := by
  refine h.step (fun p' d => ⟨upd_party_ne _ _ _ d, rfl⟩) ⟨rfl, rfl⟩ (by rw [upd_party]; exact Grows.finish _)
    (Frame.endSession st p) (Moves.endSession st p) (fun j r hr _ m _ e => .inl ⟨r, hr, e⟩) (fun t x => ?_) ⟨fun a k hk o => ?_,
      fun j r hr _ => hr⟩ (fun e x => .inl x) (fun z hz => ?_) (more := []) rfl fun e x => by cases x
  · obtain ⟨u, hu, -⟩ := x; simp [Note.steps] at hu
  · have : k.endBy p = k := endBy_self fun i w => by
      by_contra e
      obtain ⟨j, e⟩ := Option.ne_none_iff_exists'.1 e
      obtain ⟨z, hz, u, hu, t, ht, rfl, g⟩ := s.live a k hk i j w e
      obtain ⟨m, r, k', i', P⟩ := s.placed ((s.session z hz).2.2.2.2 u hu t ht).1
      have : r.nonce = a := by simpa [(find_iff.1 P.find).1] using g
      exact o m (List.mem_of_getElem? P.note) (P.nonce.symm.trans this)
    simp [State.endSession, Option.mem_def.1 hk, this]
  · rw [upd_party] at hz; simp at hz

/-- A change of p's notes alone. -/
theorem Since.notes (h : Since c K p A msg S N₀ st₀ N st) {f : Note → Note} (grows : Grows (N.party p) (f (N.party p)))
    (flying : ∀ t, Flying (f (N.party p)) t → Flying (N.party p) t ∨ A ∧ Taken (N.party p) (f (N.party p)) t)
    (shaped : ∀ z ∈ (f (N.party p)).session, z.msg.length < 2 ^ 30 ∧ ∀ u ∈ z.steps, ∀ t ∈ u.attempt,
      Shaped ((N.party p).id t) z.msg u) : Since c K p A msg S N₀ st₀ (N.upd p f) st :=
  h.step (fun p' d => ⟨upd_party_ne _ _ _ d, rfl⟩) ⟨rfl, rfl⟩ (by rw [upd_party]; exact grows) (Frame.refl p st) (Moves.refl st)
    (fun j r hr _ m _ e => .inl ⟨r, hr, e⟩) (by rw [upd_party]; exact flying) ⟨fun _ _ hk _ => hk, fun _ _ hr _ => hr⟩
    (fun e x => .inl x) (fun z hz => by rw [upd_party] at hz ⊢; simpa only [grows.id] using shaped z hz) (more := []) rfl
    fun e x => by cases x
/-- A step of p on its attempt t, as signer i, with the seal of the MACs it made and the entries it logged. -/
theorem Since.put (h : Since c K p A msg S N₀ st₀ N st) {t : ℕ} {i : Signer} {r r' : ARec} {k k' : NRec}
    (ht : t < (N.party p).attempts.length) (f : st.find (N.names.attempt ((N.party p).id t)) = some (r, k))
    (nonce : ∃ m ∈ (N.party p).nonces, r.nonce = N.names.nonce m.id) (own : k.roles (roleOf i) = p)
    (eq : r.batch.roles = k.roles) (later : Later r r' k k')
    (a : k'.live i.rev = k.live i.rev ∧ k'.spent i.rev = k.spent i.rev)
    (b : r'.message i.rev = r.message i.rev ∧ r'.challenge i.rev = r.challenge i.rev ∧ (i = 1 → r'.topHeard = r.topHeard))
    (mine : ∀ m, r'.message i = some m → r.message i = some m ∨ A ∧ m = msg ∧ Taken (N.party p) (N'.party p) t)
    (others : ∀ p' ≠ p, N'.party p' = N.party p' ∧ N'.approvals p' = N.approvals p')
    (names : N'.names = N.names ∧ N'.link = N.link) (grows : Grows (N.party p) (N'.party p))
    (flying : ∀ t, Flying (N'.party p) t → Flying (N.party p) t ∨ A ∧ Taken (N.party p) (N'.party p) t)
    (sealed : ∀ e ∈ N'.sealed, e ∈ N.sealed ∨ Entry N.names (st.put (N.names.attempt ((N.party p).id t)) r' k' []) e)
    (shaped : ∀ z ∈ (N'.party p).session, z.msg.length < 2 ^ 30 ∧ ∀ u ∈ z.steps, ∀ t ∈ u.attempt,
      Shaped ((N'.party p).id t) z.msg u)
    (more : Log) (new : Logged c K (Marked p A S N₀ st₀ N') { st.put (N.names.attempt ((N.party p).id t)) r' k' more with log := more }) :
    Since c K p A msg S N₀ st₀ N' (st.put (N.names.attempt ((N.party p).id t)) r' k' more) := by
  obtain ⟨fa, fn⟩ := find_iff.1 f
  have la := (List.getElem?_eq_some_iff.1 fa).1
  obtain ⟨m₀, hm₀, em₀⟩ := nonce
  refine h.step others names grows (Frame.put f own eq later.same.1 later.same.2 a b more) (Moves.put f later more)
    (fun j r₁ hr i₁ m w e => ?_) flying ⟨fun x k₁ hk o => ?_, fun j r₁ hr o => ?_⟩
    (fun e x => (sealed e x).imp id fun y => y.logEq (LogEq.put' _ _ _ _ _ _)) shaped rfl new
  · by_cases d : j = N.names.attempt ((N.party p).id t)
    · subst d
      obtain rfl : r₁ = r' := by simpa [State.put, la] using hr.symm
      have : i₁ = i := signer_unique (by rw [← eq, ← later.same.1.1]; exact w) own
      subst this
      rcases mine m e with x | ⟨y, z, w'⟩
      · exact .inl ⟨r, fa, x⟩
      · exact .inr ⟨y, z, t, rfl, w'⟩
    · exact .inl ⟨r₁, by simpa [State.put, List.getElem?_set, Ne.symm d] using hr, e⟩
  · have : r'.nonce ≠ x := fun y => o m₀ hm₀ (by rw [← em₀, ← later.same.1.2.1, y])
    simpa [State.put, List.getElem?_set, this] using hk
  · have : N.names.attempt ((N.party p).id t) ≠ j := o t ht
    simpa [State.put, List.getElem?_set, this] using hr
/-- A record of the state now was a record at the start of the call. -/
theorem Frame.find_back {j : ℕ} {r k} (h : Frame p st₀ st) (f : st.find j = some (r, k)) :
    ∃ r₀ k₀, st₀.find j = some (r₀, k₀) ∧ SameN k₀ k := by
  obtain ⟨fa, fn⟩ := find_iff.1 f
  obtain ⟨r₀, e₀⟩ := h.back fa
  obtain ⟨r₁, e₁, a, -⟩ := h.attempts j r₀ e₀
  obtain rfl : r₁ = r := Option.some.inj (e₁.symm.trans fa)
  have l : r₀.nonce < st₀.nonces.length := by
    rw [← h.lengths.1, ← a.2.1]; exact (List.getElem?_eq_some_iff.1 fn).1
  obtain ⟨k₁, e₂, b, -⟩ := h.nonces _ _ (List.getElem?_eq_getElem l)
  obtain rfl : k₁ = k := Option.some.inj (e₂.symm.trans (a.2.1 ▸ fn))
  exact ⟨r₀, _, find_iff.2 ⟨e₀, List.getElem?_eq_getElem l⟩, b⟩
/-- A step that asks the model nothing, or aborts there: the notes of p move, and its session may end in the model. -/
theorem Since.quiet (h : Since c K p A msg S N₀ st₀ N st) (s₀ : Sound p (N₀.party p) N₀.names st₀)
    (hst : st' = st ∨ st' = st.endSession p)
    (others : ∀ p' ≠ p, N'.party p' = N.party p' ∧ N'.approvals p' = N.approvals p')
    (names : N'.names = N.names ∧ N'.link = N.link) (grows : Grows (N.party p) (N'.party p))
    (flying : ∀ t, Flying (N'.party p) t → Flying (N.party p) t ∨ A ∧ Taken (N.party p) (N'.party p) t)
    (sealed : N'.sealed = N.sealed)
    (shaped : ∀ z ∈ (N'.party p).session, z.msg.length < 2 ^ 30 ∧ ∀ u ∈ z.steps, ∀ t ∈ u.attempt,
      Shaped ((N'.party p).id t) z.msg u) : Since c K p A msg S N₀ st₀ N' st' := by
  rcases hst with rfl | rfl
  · exact h.step others names grows (Frame.refl p _) (Moves.refl _) (fun j r hr _ m _ e => .inl ⟨r, hr, e⟩) flying
      ⟨fun _ _ hk _ => hk, fun _ _ hr _ => hr⟩ (fun e x => .inl (sealed ▸ x)) shaped (more := []) rfl fun e x => by cases x
  · refine h.step others names grows (Frame.endSession st p) (Moves.endSession st p) (fun j r hr _ m _ e => .inl ⟨r, hr, e⟩)
      flying ⟨fun a k hk o => ?_, fun _ _ hr _ => hr⟩ (fun e x => .inl (sealed ▸ x)) shaped (more := []) rfl
      fun e x => by cases x
    have o₀ : ∀ m ∈ (N₀.party p).nonces, N₀.names.nonce m.id ≠ a := fun m hm => by
      have : m.id ∈ (N.party p).nonces.map (·.id) := h.grows.ids ▸ List.mem_map_of_mem hm
      obtain ⟨m₁, h₁, e₁⟩ := List.mem_map.1 this
      rw [← h.names.1, ← e₁]; exact o m₁ h₁
    have l : a < st₀.nonces.length := h.frame.lengths.1 ▸ (List.getElem?_eq_some_iff.1 hk).1
    have e₀ := h.unheld.1 a _ (List.getElem?_eq_getElem l) o₀
    obtain rfl : st₀.nonces[a] = k := Option.some.inj (e₀.symm.trans hk)
    have : st₀.nonces[a].endBy p = st₀.nonces[a] := endBy_self fun i w => by
      by_contra e
      obtain ⟨j, e⟩ := Option.ne_none_iff_exists'.1 e
      obtain ⟨z, hz, u, hu, t, ht, rfl, g⟩ := s₀.live a _ (List.getElem?_eq_getElem l) i j w e
      obtain ⟨m, r, k', i', P⟩ := s₀.placed ((s₀.session z hz).2.2.2.2 u hu t ht).1
      have : r.nonce = a := by simpa [(find_iff.1 P.find).1] using g
      exact o₀ m (List.mem_of_getElem? P.note) (P.nonce.symm.trans this)
    simp [State.endSession, e₀, this]
/-- The end of p's session, at any point of a call that began from sound notes. -/
theorem Since.endSession' (h : Since c K p A msg S N₀ st₀ N st) (s₀ : Sound p (N₀.party p) N₀.names st₀) :
    Since c K p A msg S N₀ st₀ (N.upd p Note.finish) (st.endSession p) :=
  h.quiet s₀ (.inr rfl) (fun p' d => ⟨upd_party_ne _ _ _ d, rfl⟩) ⟨rfl, rfl⟩ (by rw [upd_party]; exact Grows.finish _)
    (fun t ⟨u, hu, _⟩ => by simp [Note.steps] at hu) rfl fun z hz => by rw [upd_party] at hz; simp at hz
/-- The step at position pos gives way to u', and one nonce is marked. -/
theorem moved {n n' : Note} {z : Session} {pos a : ℕ} {u u' : Stage} {f : NonceNote → NonceNote} (hz : n.session = some z)
    (hu : z.steps[pos]? = some u) (b : n'.batches = n.batches) (at' : n'.attempts = n.attempts)
    (o : n'.nonces = n.nonces.modify a f) (hf : ∀ m, (f m).id = m.id ∧ (m.spent = true → (f m).spent = true))
    (s : n'.session = some { z with steps := z.steps.set pos u' })
    (hu' : u' = .done ∨ u'.attempt = u.attempt ∧ ∀ t ∈ u'.attempt, Shaped (n.id t) z.msg u')
    (old : z.msg.length < 2 ^ 30 ∧ ∀ u ∈ z.steps, ∀ t ∈ u.attempt, Shaped (n.id t) z.msg u) :
    Grows n n' ∧ (∀ t, Flying n' t → Flying n t) ∧
      ∀ z' ∈ n'.session, z'.msg.length < 2 ^ 30 ∧ ∀ u ∈ z'.steps, ∀ t ∈ u.attempt, Shaped (n'.id t) z'.msg u := by
  have g : Grows n n' := by
    refine ⟨b, by rw [at'], fun t x => at' ▸ x, fun t x => ?_, ?_⟩
    · simp only [Note.spent, at', o, List.getElem?_modify] at x ⊢
      cases e : n.nonces[n.attempts[t]!.nonce]? with
      | none => rfl
      | some m =>
        rw [e] at x
        simp only [Option.map_eq_map, Option.map_some, Option.elim] at x ⊢
        split
        exacts [(hf m).2 x, x]
    · rw [o]
      refine List.ext_getElem (by simp) fun x y w => ?_
      simp only [List.getElem_map, List.getElem_modify]
      split <;> simp [(hf _).1]
  refine ⟨g, fun t ⟨w, hw, e⟩ => ?_, fun z' hz' => ?_⟩
  · simp only [Note.steps, s, Option.elim] at hw
    rcases List.mem_or_eq_of_mem_set hw with y | rfl
    · exact ⟨w, by simpa [Note.steps, hz] using y, e⟩
    · rcases hu' with rfl | ⟨y, -⟩
      · cases e
      · exact ⟨u, by simpa [Note.steps, hz] using List.mem_of_getElem? hu, y ▸ e⟩
  · obtain rfl := Option.some.inj (s.symm.trans hz')
    refine ⟨old.1, fun w hw t ht => ?_⟩
    rw [g.id]
    rcases List.mem_or_eq_of_mem_set hw with y | rfl
    · exact old.2 w y t ht
    · rcases hu' with rfl | ⟨-, y⟩
      · cases ht
      · exact y t ht

end Refine.Nunatak.Code
