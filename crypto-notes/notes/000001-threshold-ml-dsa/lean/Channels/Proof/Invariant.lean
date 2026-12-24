import Channels.Proof.State
/-! The invariant behind authentication, and the changes of state that keep it. -/
noncomputable section
namespace Channels
open Common Consensus Classical

variable (G : Setting) (n m N : ℕ)

/-- Why party i has signed a string. -/
def Why (st : State) (i : ℕ) (msg : Bytes) : Prop :=
  (∃ (b : ℕ) (t : Session) (ct : Bytes), st.sessions[b]? = some t ∧ t.dialer = false ∧ t.ct = some ct ∧
    msg = t.signed listenerLabel ct) ∨
  (∃ (b : ℕ) (t : Session) (ct : Bytes) (e : ℕ), st.sessions[b]? = some t ∧ t.dialer = true ∧ t.ct = some ct ∧
    t.ended = some e ∧ t.accepted ∧ msg = t.signed dialerLabel ct) ∨
  (∃ ns x, ¬ (listenerLabel <:+ ns ∨ dialerLabel <:+ ns) ∧ msg = frame ns x) ∨ (i, msg) ∈ st.used
/-- The lengths and flags of session a among len sessions. -/
structure Formed (len a : ℕ) (s : Session) : Prop where
  ek : s.ek.length = G.ekLen
  ct : ∀ c, s.ct = some c → c.length = G.ctLen ∧ s.peer.length = s.me.length ∧ (s.dialer = true → s.ended ≠ none)
  listener : s.dialer = false → s.ct ≠ none
  accepted : s.accepted → s.ended ≠ none
  ended : ∀ e, s.ended = some e → e ≤ len
structure Base (st : State) (K : Store) : Prop where
  pks : st.pks = K.1.map (·.1)
  keys : K.1.length ≤ N
  leak : ∀ i, .leak i ∈ K.2 → i ∈ st.corrupt
  sign : ∀ i msg, .sign i msg ∈ K.2 → Why st i msg
  formed : ∀ a s, st.sessions[a]? = some s → Formed G st.sessions.length a s
  few : st.sessions.length ≤ n
  uses : st.used.length ≤ m
/-- The string is one whose signature session s would take. -/
def Holds (s : Session) (msg : Bytes) : Prop :=
  if s.dialer then ∃ ct, msg = s.signed listenerLabel ct else ∃ ct, s.ct = some ct ∧ msg = s.signed dialerLabel ct
structure Good (st : State) : Prop where
  safe : ∀ (a : ℕ) s, st.sessions[a]? = some s → s.ended = none → ¬ s.spoiled →
    ∃ j, Named G st j s.peer ∧ j ∉ st.corrupt ∧ ∀ msg, (j, msg) ∈ st.used → ¬ Holds s msg
  ek : ∀ (a b : ℕ) s t, a < b → st.sessions[a]? = some s → st.sessions[b]? = some t → t.dialer = true → s.ek ≠ t.ek
  ct : ∀ (a b : ℕ) s t, a < b → st.sessions[a]? = some s → st.sessions[b]? = some t → t.dialer = false →
    (s.dialer = false ∨ ∃ e ≤ b, s.ended = some e) → s.ct ≠ t.ct
  link : ∀ a, Clean st a → ∃ b, Link st a b ∨ Link st b a
  calm : ¬ st.rushed
/-- The keys whose names are compared. -/
def drawn (K : Store) : List (Bytes × Bytes) := K.1.map fun k => (nameLabel, k.1)
def seen (K : Store) : List (Bytes × Bytes) :=
  drawn K ++ K.2.filterMap fun | .shown pk _ _ => some (nameLabel, pk) | _ => none
def Apart (K : Store) : Prop := G.digests → ∀ x ∈ drawn K, ∀ y ∈ seen K, G.hash x.1 x.2 = G.hash y.1 y.2 → x = y
def Safe (K : Store) : Prop := (∀ i < N, ¬ Forged G.toSuite i K) ∧ Apart G K
def Inv (st : State) (K : Store) : Prop := Base G n m N st K ∧ (Safe G N K → Good G st)

variable {G n m N} {st st' : State} {K K' : Store} {a b i : ℕ} {s t : Session}

theorem Good.whole (h : Good G st) : ¬ Broken st := by
  rintro (r | ⟨a, hc, hn⟩)
  · exact h.calm r
  obtain ⟨b, hb⟩ := h.link a hc
  refine hn ⟨b, hb, fun b' s t hs ht p => ?_⟩
  have key : ∀ u, st.sessions[b]? = some u → Partner s u → b' = b := fun u hu q => by
    by_contra ne
    have same : t.dialer = u.dialer := by
      have := p.1; have := q.1
      cases h1 : s.dialer <;> cases h2 : t.dialer <;> cases h3 : u.dialer <;> simp_all
    have e1 : t.ek = u.ek := p.2.2.2.2.1.symm.trans q.2.2.2.2.1
    have e2 : t.ct = u.ct := p.2.2.2.2.2.1.symm.trans q.2.2.2.2.2.1
    cases hd : u.dialer
    · rcases Nat.lt_or_gt_of_ne ne with l | l
      · exact h.ct _ _ _ _ l ht hu hd (.inl (same ▸ hd)) e2
      · exact h.ct _ _ _ _ l hu ht (same ▸ hd) (.inl hd) e2.symm
    · rcases Nat.lt_or_gt_of_ne ne with l | l
      · exact h.ek _ _ _ _ l ht hu hd e1
      · exact h.ek _ _ _ _ l hu ht (same ▸ hd) e1.symm
  rcases hb with ⟨x, y, _, hx, hy, _, q, _⟩ | ⟨x, y, _, hx, hy, _, q, _⟩
  · cases hx.symm.trans hs; exact key y hy q
  · cases hy.symm.trans hs; exact key x hx q.symm

theorem Safe.back (h : Safe G N K') (h1 : K.1 <+: K'.1) (h2 : K.2 <:+ K'.2) : Safe G N K := by
  refine ⟨fun i hi ⟨pk, sk, msg, sig, before, e, sf, rest⟩ => h.1 i hi ⟨pk, sk, msg, sig, before, ?_, sf.trans h2, rest⟩, ?_⟩
  · obtain ⟨x, hx⟩ := h1
    rw [← hx, List.getElem?_append_left (List.getElem?_eq_some_iff.1 e).1]; exact e
  · have sub0 : ∀ x ∈ drawn K, x ∈ drawn K' := fun x hx => (h1.map _).subset hx
    have sub : ∀ x ∈ seen K, x ∈ seen K' := fun x hx => by
      simp only [seen, List.mem_append, List.mem_filterMap] at hx ⊢
      exact hx.imp (sub0 x) fun ⟨k, hk, e⟩ => ⟨k, h2.subset hk, e⟩
    exact fun d x hx y hy => h.2 d x (sub0 x hx) y (sub y hy)

theorem Why.moves {msg : Bytes} (h : Why st i msg) (mv : Moves st st') : Why st' i msg := by
  rcases h with ⟨b, t, ct, ht, d, c, e⟩ | ⟨b, t, ct, x, ht, d, c, en, acc, e⟩ | h | h
  · obtain ⟨t', ht', l⟩ := mv.sessions _ _ ht
    exact .inl ⟨b, t', ct, ht', l.dialer ▸ d, l.listener d ▸ c, (l.signed _ _).symm ▸ e⟩
  · obtain ⟨t', ht', l⟩ := mv.sessions _ _ ht
    obtain ⟨c1, c2, c3, -⟩ := l.closed x en
    exact .inr (.inl ⟨b, t', ct, x, ht', l.dialer ▸ d, c2 ▸ c, c1, c3.2 acc, (l.signed _ _).symm ▸ e⟩)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr (mv.used _ h)))

/-- An entry in the log of the store, with no change of the sessions. -/
theorem Inv.log (h : Inv G n m N st K) (c : KeyCall) (hl : ∀ i, c = .leak i → i ∈ st.corrupt)
    (hs : ∀ i msg, c = .sign i msg → Why st i msg) : Inv G n m N st (K.1, c :: K.2) := by
  obtain ⟨B, g⟩ := h
  refine ⟨⟨B.pks, B.keys, fun i hi => ?_, fun i msg hi => ?_, B.formed, B.few, B.uses⟩,
    fun sf => g (sf.back List.prefix_rfl (List.suffix_cons _ _))⟩
  · exact (List.mem_cons.1 hi).elim (fun e => hl i e.symm) (B.leak i)
  · exact (List.mem_cons.1 hi).elim (fun e => hs i msg e.symm) (B.sign i msg)

theorem Inv.draw (h : Inv G n m N st K) (k : Bytes × Bytes) (hk : K.1.length < N) :
    Inv G n m N { st with pks := st.pks ++ [k.1] } (K.1 ++ [k], .draw :: K.2) := by
  obtain ⟨B, g⟩ := h
  refine ⟨⟨by simp [B.pks], by simpa using hk, fun i hi => B.leak i (by simpa using hi),
    fun i msg hi => B.sign i msg (by simpa using hi), B.formed, B.few, B.uses⟩, fun sf => ?_⟩
  have g := g (sf.back (List.prefix_append _ _) (List.suffix_cons _ _))
  refine ⟨fun a s hs e ns => ?_, g.ek, g.ct, g.link, g.calm⟩
  obtain ⟨j, ⟨pk, hp, hn⟩, r⟩ := g.safe a s hs e ns
  refine ⟨j, ⟨pk, ?_, hn⟩, r⟩
  show (st.pks ++ [k.1])[j]? = _
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 hp).1]; exact hp

theorem Inv.tested (h : Inv G n m N st K) (x : Option ℕ) : Inv G n m N { st with tested := x } K :=
  ⟨⟨h.1.pks, h.1.keys, h.1.leak, h.1.sign, h.1.formed, h.1.few, h.1.uses⟩,
    fun sf => ⟨(h.2 sf).safe, (h.2 sf).ek, (h.2 sf).ct, (h.2 sf).link, (h.2 sf).calm⟩⟩
theorem Inv.rush (h : Inv G n m N st K) (x : Prop) (hx : Safe G N K → ¬ x) : Inv G n m N { st with rushed := x } K :=
  ⟨⟨h.1.pks, h.1.keys, h.1.leak, h.1.sign, h.1.formed, h.1.few, h.1.uses⟩,
    fun sf => ⟨(h.2 sf).safe, (h.2 sf).ek, (h.2 sf).ct, (h.2 sf).link, hx sf⟩⟩

/-- Party i is corrupted or used. -/
theorem Inv.spoil (h : Inv G n m N st K) (i : ℕ) (cor : List ℕ) (used : List (ℕ × Bytes))
    (h1 : ∀ j ∈ st.corrupt, j ∈ cor) (h2 : ∀ j ∈ cor, j = i ∨ j ∈ st.corrupt) (h3 : ∀ x ∈ st.used, x ∈ used)
    (h4 : ∀ x ∈ used, x.1 = i ∨ x ∈ st.used) (h5 : used.length ≤ m) :
    Inv G n m N { Channels.spoil G st i with corrupt := cor, used := used } K := by
  obtain ⟨B, g⟩ := h
  have mv : Moves st { Channels.spoil G st i with corrupt := cor, used := used } := ⟨spoil_sessions i, fun _ h => h, h3⟩
  have back : ∀ {a : ℕ} {s'}, (Channels.spoil G st i).sessions[a]? = some s' →
      ∃ s, st.sessions[a]? = some s ∧ s' = spoilt G st i s := fun h => by
    rw [spoil_get, Option.map_eq_some_iff] at h
    exact h.imp fun _ x => ⟨x.1, x.2.symm⟩
  refine ⟨⟨B.pks, B.keys, fun j hj => h1 j (B.leak j hj), fun j msg hj => (B.sign j msg hj).moves mv,
    fun a s' hs => ?_, (spoil_length i).le.trans B.few, h5⟩, fun sf => ?_⟩
  · obtain ⟨s, hs₀, rfl⟩ := back hs
    have f := B.formed a s hs₀
    exact ⟨f.ek, f.ct, f.listener, f.accepted, fun e he => (f.ended e he).trans (spoil_length i).ge⟩
  have g := g sf
  refine ⟨fun a s' hs e ns => ?_, fun a b s' t' l hs ht => ?_, fun a b s' t' l hs ht => ?_, fun a ⟨s', hs, acc, ns⟩ => ?_,
    g.calm⟩
  · obtain ⟨s, hs₀, rfl⟩ := back hs
    have ns : ¬ (s.spoiled ∨ s.ended = none ∧ Named G st i s.peer) := ns
    obtain ⟨j, hj, c, u⟩ := g.safe a s hs₀ e fun x => ns (.inl x)
    have ne : j ≠ i := fun x => ns (.inr ⟨e, x ▸ hj⟩)
    exact ⟨j, hj, fun x => (h2 j x).elim ne c, fun msg x => (h4 _ x).elim (fun y => absurd y ne) (u msg)⟩
  · obtain ⟨s, hs₀, rfl⟩ := back hs
    obtain ⟨t, ht₀, rfl⟩ := back ht
    exact g.ek a b s t l hs₀ ht₀
  · obtain ⟨s, hs₀, rfl⟩ := back hs
    obtain ⟨t, ht₀, rfl⟩ := back ht
    exact g.ct a b s t l hs₀ ht₀
  · obtain ⟨s, hs₀, rfl⟩ := back hs
    obtain ⟨b, hb⟩ := g.link a ⟨s, hs₀, acc, fun x => ns (.inl x)⟩
    exact ⟨b, hb.imp (·.moves mv) (·.moves mv)⟩

/-- A session starts on a value that has not occurred. -/
theorem Inv.add (h : Inv G n m N st K) (s : Session) (hn : st.sessions.length < n)
    (f : Formed G (st.sessions.length + 1) st.sessions.length s) (ha : ¬ s.accepted) (hu : Unsafe G st s.peer → s.spoiled)
    (h1 : ∀ x ∈ st.used, ¬ Holds s x.2) (h2 : s.dialer = true → ∀ t ∈ st.sessions, t.ek ≠ s.ek)
    (h3 : s.dialer = false → ∀ t ∈ st.sessions, t.ct ≠ s.ct) : Inv G n m N (st.add s) K := by
  obtain ⟨B, g⟩ := h
  have mv : Moves st (st.add s) := .add s
  refine ⟨⟨B.pks, B.keys, B.leak, fun j msg hj => (B.sign j msg hj).moves mv, fun a t ht => ?_, by simpa using hn,
    B.uses⟩, fun sf => ?_⟩
  · rw [add_length]
    rcases of_add ht with ⟨rfl, rfl⟩ | ht
    · exact f
    · have f := B.formed a t ht
      exact ⟨f.ek, f.ct, f.listener, f.accepted, fun e he => (f.ended e he).trans (Nat.le_succ _)⟩
  have g := g sf
  have old : ∀ {a b : ℕ} {x y}, a < b → (st.add s).sessions[a]? = some x → (st.add s).sessions[b]? = some y →
      st.sessions[a]? = some x := fun l hx hy => by
    have := lt_of_get hy
    rw [add_length] at this
    exact (of_add hx).resolve_left fun e => by omega
  refine ⟨fun a t ht e ns => ?_, fun a b x y l hx hy d => ?_, fun a b x y l hx hy d o => ?_, fun a ⟨t, ht, acc, ns⟩ => ?_,
    g.calm⟩
  · rcases of_add ht with ⟨rfl, rfl⟩ | ht
    · have : ¬ Unsafe G st t.peer := fun x => ns (hu x)
      obtain ⟨j, hj⟩ := not_not.1 (not_or.1 this).1
      exact ⟨j, hj, fun x => (not_or.1 this).2 ⟨j, x, hj⟩, fun msg x => h1 _ x⟩
    · exact g.safe a t ht e ns
  · rcases of_add hy with ⟨rfl, rfl⟩ | hy'
    · exact h2 d x (List.mem_of_getElem? (old l hx hy))
    · exact g.ek a b x y l (old l hx hy) hy' d
  · rcases of_add hy with ⟨rfl, rfl⟩ | hy'
    · exact h3 d x (List.mem_of_getElem? (old l hx hy))
    · exact g.ct a b x y l (old l hx hy) hy' d o
  · rcases of_add ht with ⟨rfl, rfl⟩ | ht
    · exact absurd acc ha
    · obtain ⟨b, hb⟩ := g.link a ⟨t, ht, acc, ns⟩
      exact ⟨b, hb.imp (·.moves mv) (·.moves mv)⟩

/-- One session changes. It either stays as it was but for the mark of a reveal, or it ends now. -/
theorem Inv.put {s' : Session} (h : Inv G n m N st K) (hs : st.sessions[a]? = some s) (l : Later s s')
    (f : Formed G st.sessions.length a s')
    (how : s'.ended = s.ended ∧ s'.ct = s.ct ∧ s'.spoiled = s.spoiled ∧ s'.accepted = s.accepted ∨
      s'.ended = some st.sessions.length ∧ (Safe G N K → s'.accepted → ¬ s'.spoiled →
        ∃ b, Link (st.put a s') a b ∨ Link (st.put a s') b a)) : Inv G n m N (st.put a s') K := by
  obtain ⟨B, g⟩ := h
  have mv : Moves st (st.put a s') := .put hs l
  refine ⟨⟨B.pks, B.keys, B.leak, fun j msg hj => (B.sign j msg hj).moves mv, fun b t ht => ?_, by simpa using B.few,
    B.uses⟩, fun sf => ?_⟩
  · rw [put_length]
    rcases of_put ht with ⟨rfl, rfl⟩ | ⟨-, ht⟩
    · exact f
    · exact B.formed b t ht
  have g := g sf
  have back : ∀ {b : ℕ} {y}, (st.put a s').sessions[b]? = some y → ∃ x, st.sessions[b]? = some x ∧ Later x y ∧
      (y.ended = x.ended ∧ y.ct = x.ct ∨ y.ended = some st.sessions.length) := fun hy => by
    rcases of_put hy with ⟨rfl, rfl⟩ | ⟨-, hy⟩
    · exact ⟨s, hs, l, how.imp (fun x => ⟨x.1, x.2.1⟩) (·.1)⟩
    · exact ⟨_, hy, .refl _, .inl ⟨rfl, rfl⟩⟩
  refine ⟨fun b t ht e ns => ?_, fun b c x y lt hx hy d => ?_, fun b c x y lt hx hy d o => ?_,
    fun b ⟨t, ht, acc, ns⟩ => ?_, g.calm⟩
  · rcases of_put ht with ⟨rfl, rfl⟩ | ⟨-, ht⟩
    · rcases how with ⟨e1, e2, e3, -⟩ | ⟨e1, -⟩
      · obtain ⟨j, hj, c, u⟩ := g.safe b s hs (e1 ▸ e) (e3 ▸ ns)
        refine ⟨j, l.peer ▸ hj, c, fun msg x => ?_⟩
        simpa only [Holds, l.dialer, l.signed, e2] using u msg x
      · simp [e1] at e
    · exact g.safe b t ht e ns
  · obtain ⟨x', hx', lx, -⟩ := back hx
    obtain ⟨y', hy', ly, -⟩ := back hy
    rw [lx.ek, ly.ek]; exact g.ek b c x' y' lt hx' hy' (ly.dialer ▸ d)
  · obtain ⟨x', hx', lx, ox⟩ := back hx
    obtain ⟨y', hy', ly, -⟩ := back hy
    have dy : y'.dialer = false := ly.dialer ▸ d
    rw [ly.listener dy]
    rcases o with o | ⟨e, le, o⟩
    · rw [lx.listener (lx.dialer ▸ o)]; exact g.ct b c x' y' lt hx' hy' dy (.inl (lx.dialer ▸ o))
    · rcases ox with ⟨e1, e2⟩ | e1
      · rw [e2]; exact g.ct b c x' y' lt hx' hy' dy (.inr ⟨e, le, e1 ▸ o⟩)
      · have := lt_of_get hy'
        cases e1.symm.trans o
        omega
  · rcases of_put ht with ⟨rfl, rfl⟩ | ⟨-, ht⟩
    · rcases how with ⟨-, -, e3, e4⟩ | ⟨-, k⟩
      · obtain ⟨c, hc⟩ := g.link b ⟨s, hs, e4 ▸ acc, e3 ▸ ns⟩
        exact ⟨c, hc.imp (·.moves mv) (·.moves mv)⟩
      · exact k sf acc ns
    · obtain ⟨c, hc⟩ := g.link b ⟨t, ht, acc, ns⟩
      exact ⟨c, hc.imp (·.moves mv) (·.moves mv)⟩

/-- With no forgery and no collision, a signature that passes under the name of an uncorrupted party was asked of it. -/
theorem asked {peer msg sig : Bytes} {j : ℕ} (B : Base G n m N st K)
    (sf : Safe G N (K.1, .shown (keyOf G peer sig) msg (bare G sig) :: K.2)) (v : Verifies G peer msg sig)
    (hj : Named G st j peer) (hc : j ∉ st.corrupt) : Why st j msg := by
  obtain ⟨pk, hp, hn⟩ := hj
  rw [B.pks, List.getElem?_map, Option.map_eq_some_iff] at hp
  obtain ⟨⟨_, sk⟩, hk, rfl⟩ := hp
  rename_i pk
  have e : keyOf G peer sig = pk := by
    have v1 := v.1.trans hn.symm
    unfold name at v1
    split at v1
    · have := sf.2 ‹_› (nameLabel, pk) (List.mem_map.2 ⟨_, List.mem_of_getElem? hk, rfl⟩) (nameLabel, keyOf G peer sig)
        (by simp [seen]) (Subtype.ext v1.symm)
      exact (Prod.mk.inj this).2.symm
    · exact v1
  have lt : j < N := (List.getElem?_eq_some_iff.1 hk).1.trans_le B.keys
  by_contra hw
  exact sf.1 j lt ⟨pk, sk, msg, bare G sig, K.2, hk, e ▸ List.suffix_rfl, e ▸ v.2, fun x => hw (B.sign _ _ x),
    fun x => hc (B.leak _ x)⟩

/-- A clean dialer that passes the listener's signature has its partner. -/
theorem link_dialer {ct : Bytes} {s' : Session} (B : Base G n m N st K) (g : Good G st) (hs : st.sessions[a]? = some s)
    (d : s.dialer = true) (lc : ct.length = G.ctLen) (lp : s.peer.length = s.me.length) {j : ℕ}
    (w : Why st j (s.signed listenerLabel ct)) (u : ∀ msg, (j, msg) ∈ st.used → ¬ Holds s msg) (l : Later s s')
    (e1 : s'.ct = some ct) (e2 : s'.ended = some st.sessions.length) (e3 : s'.accepted) :
    ∃ b, Link (st.put a s') a b := by
  rcases w with ⟨b, t, c, ht, dt, hc, e⟩ | ⟨b, t, c, x, -, -, -, -, -, e⟩ | ⟨ns, x, hn, e⟩ | w
  · have f := B.formed b t ht
    obtain ⟨p1, p2, p3, p4, rfl⟩ := signed_inj d dt lp (f.ct c hc).2.1 ((B.formed a s hs).ek.trans f.ek.symm)
      (lc.trans (f.ct c hc).1.symm) e
    have ne : b ≠ a := fun x => by subst x; cases hs.symm.trans ht; simp [d] at dt
    have lt : a < b := by
      by_contra x
      exact g.ek b a t s (by omega) ht hs d p4.symm
    refine ⟨b, s', t, _, put_self s' hs, (put_ne s' ne).trans ht, l.dialer ▸ d, ?_, e3, lt, e2, lt_of_get ht⟩
    simp only [Partner, l.dialer, l.ns, l.me, l.peer, l.ek, e1, d, dt, hc]
    simp [p1, p2, p3, p4]
  · exact absurd (frame_inj e).1 labels_apart
  · exact absurd (.inl ((frame_inj e).1 ▸ List.suffix_append _ _)) hn
  · exact absurd (by simp only [Holds, d, if_true]; exact ⟨ct, rfl⟩) (u _ w)

/-- A clean listener that passes the dialer's signature has its partner. -/
theorem link_listener {ct : Bytes} {s' : Session} (B : Base G n m N st K) (g : Good G st) (hs : st.sessions[a]? = some s)
    (d : s.dialer = false) (hct : s.ct = some ct) {j : ℕ}
    (w : Why st j (s.signed dialerLabel ct)) (u : ∀ msg, (j, msg) ∈ st.used → ¬ Holds s msg) (l : Later s s') :
    ∃ b, Link (st.put a s') b a := by
  rcases w with ⟨b, t, c, -, -, -, e⟩ | ⟨b, t, c, x, ht, dt, hc, en, acc, e⟩ | ⟨ns, x, hn, e⟩ | w
  · exact absurd (frame_inj e).1.symm labels_apart
  · have f := B.formed b t ht
    have fs := B.formed a s hs
    obtain ⟨p1, p2, p3, p4, rfl⟩ := signed_inj dt d (f.ct c hc).2.1 (fs.ct ct hct).2.1 (f.ek.trans fs.ek.symm)
      ((f.ct c hc).1.trans (fs.ct ct hct).1.symm) e.symm
    have ne : b ≠ a := fun x => by subst x; cases hs.symm.trans ht; simp [d] at dt
    have lt : b < a := by
      by_contra x
      exact g.ek a b s t (by omega) hs ht dt p4.symm
    have le : a < x := by
      by_contra y
      exact g.ct b a t s lt ht hs d (.inr ⟨x, by omega, en⟩) (hc.trans hct.symm)
    refine ⟨b, t, s', x, (put_ne s' ne).trans ht, put_self s' hs, dt, ?_, acc, lt, en, le⟩
    simp only [Partner, l.dialer, l.ns, l.me, l.peer, l.ek, l.listener d, d, dt, hc, hct]
    simp [p1, p2, p3, p4]
  · exact absurd (.inr ((frame_inj e).1 ▸ List.suffix_append _ _)) hn
  · exact absurd (by simp only [Holds, d, Bool.false_eq_true, if_false]; exact ⟨ct, hct, rfl⟩) (u _ w)

end Channels
