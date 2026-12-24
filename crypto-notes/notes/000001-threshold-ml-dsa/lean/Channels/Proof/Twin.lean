import Channels.Proof.Tools
/-! The game with the values of one pair drawn early, and the game with a planted challenge, are twins. -/
noncomputable section
namespace Channels
open Common Consensus Classical
open scoped ENNReal

variable {G : Setting} {n m d l a : ℕ} {st st' : State} {fake : Option Key} {seed c : Bytes}

/-- The box whose seed at d and coins at l are given. -/
def given (G : Setting) (d l : ℕ) (seed c : Option Bytes) : Box KeyCall fun _ => Option Bytes where
  gen a := match seed with
    | some x => if a = d then pure (x, G.pub x) else (real G).gen a
    | none => (real G).gen a
  enc a ek input := match c with
    | some x => if a = l then pure (x, (G.enc ek x).1, G.kdf (G.enc ek x).2 (input (G.enc ek x).1)) else (real G).enc a ek input
    | none => (real G).enc a ek input
  dec _ _ seed ct input := G.kdf (G.dec seed ct) input

/-- The pair (d, l) can still be the fresh tested pair. -/
structure Alive (d l : ℕ) (st : State) : Prop where
  lt : d < l
  dialer : ∀ s, st.sessions[d]? = some s → s.dialer = true ∧ ¬ s.shown ∧
    ∀ e, s.ended = some e → l < e ∧ ∀ t, st.sessions[l]? = some t → s.ct = t.ct
  listener : ∀ t, st.sessions[l]? = some t → t.dialer = false ∧ ¬ t.shown ∧
    ∀ s, st.sessions[d]? = some s → s.ns = t.ns ∧ s.me = t.peer ∧ s.peer = t.me ∧ s.ek = t.ek
  tested : ∀ a, st.tested = some a → a = d ∨ a = l

theorem Alive.back (h : Alive d l st') (mv : Moves st st') : Alive d l st := by
  refine ⟨h.lt, fun s hs => ?_, fun t ht => ?_, fun a x => h.tested a (mv.tested a x)⟩
  · obtain ⟨s', hs', ls⟩ := mv.sessions _ _ hs
    obtain ⟨h1, h2, h3⟩ := h.dialer s' hs'
    refine ⟨ls.dialer ▸ h1, fun x => h2 (ls.shown x), fun e he => ?_⟩
    obtain ⟨c1, c2, -⟩ := ls.closed e he
    refine ⟨(h3 e c1).1, fun t ht => ?_⟩
    obtain ⟨t', ht', lt⟩ := mv.sessions _ _ ht
    rw [← c2, (h3 e c1).2 t' ht', lt.listener (lt.dialer ▸ (h.listener t' ht').1)]
  · obtain ⟨t', ht', lt⟩ := mv.sessions _ _ ht
    obtain ⟨h1, h2, h3⟩ := h.listener t' ht'
    refine ⟨lt.dialer ▸ h1, fun x => h2 (lt.shown x), fun s hs => ?_⟩
    obtain ⟨s', hs', ls⟩ := mv.sessions _ _ hs
    simpa only [ls.ns, ls.me, ls.peer, ls.ek, lt.ns, lt.me, lt.peer, lt.ek] using h3 s' hs'
theorem dead_stays {Q : Type} {R : Q → Type} (ask : KeyCall → Prog Q R (Option Bytes)) (box : Box Q R) (f : Option Key)
    (x : Call) (st : State) (h : ¬ Alive d l st) : Leaves (fun r => ¬ Alive d l r.2) (answer G n m ask box f x st) :=
  leaves_mono (answer_moves G n m ask box f x st) fun _ mv y => h (y.back mv)

theorem Pair.alive (h : Pair d l st) : Alive d l st := by
  obtain ⟨⟨a, u, ta, -, hu, su, pu⟩, ⟨s, t, e, hs, ht, sd, p, -, lt, en, le⟩, w⟩ := h
  have td : t.dialer = false := by have := p.1; cases h : t.dialer <;> simp_all
  have un : ¬ s.shown ∧ ¬ t.shown := by
    rcases w with ⟨w, -⟩ | ⟨w, -⟩ <;> cases ta.symm.trans w
    · cases hu.symm.trans hs; exact ⟨su, pu t (List.mem_of_getElem? ht) p⟩
    · cases hu.symm.trans ht; exact ⟨pu s (List.mem_of_getElem? hs) p.symm, su⟩
  refine ⟨lt, fun s' hs' => ?_, fun t' ht' => ?_, fun b hb => ?_⟩
  · cases hs.symm.trans hs'
    refine ⟨sd, un.1, fun e' he => ?_⟩
    cases en.symm.trans he
    exact ⟨le, fun t' ht' => by cases ht.symm.trans ht'; exact p.2.2.2.2.2.1⟩
  · cases ht.symm.trans ht'
    exact ⟨td, un.2, fun s' hs' => by cases hs.symm.trans hs'; exact ⟨p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1⟩⟩
  · rcases w with ⟨w, -⟩ | ⟨w, -⟩ <;> cases hb.symm.trans w
    exacts [.inl rfl, .inr rfl]

/-- The sessions d and l without their secrets, and with the string that a test returns as their key. -/
def blank (d l : ℕ) (fake : Option Key) (a : ℕ) (s : Session) : Session :=
  { s with secret := if a = d ∨ a = l then [] else s.secret
           keys := if a = d ∨ a = l then s.keys.map fun k => (k.1, k.2.1, fake.getD k.2.2) else s.keys }
def mask (d l : ℕ) (fake : Option Key) (st : State) : State :=
  { st with sessions := st.sessions.mapIdx (blank d l fake) }
theorem blank_other (h : ¬ (a = d ∨ a = l)) (s : Session) : blank d l fake a s = s := by simp [blank, h]
theorem mask_get (a : ℕ) : (mask d l fake st).sessions[a]? = st.sessions[a]?.map (blank d l fake a) := by
  simp [mask, List.getElem?_mapIdx]
@[simp] theorem mask_length : (mask d l fake st).sessions.length = st.sessions.length := by simp [mask]
theorem mask_put (a : ℕ) (s : Session) :
    mask d l fake (st.put a s) = (mask d l fake st).put a (blank d l fake a s) := by
  simp only [mask, State.put, State.mk.injEq, true_and, and_true]
  refine List.ext_getElem? fun b => ?_
  simp only [List.getElem?_mapIdx, List.getElem?_set, List.length_mapIdx]
  split
  · rename_i e; subst e; split <;> rfl
  · rfl
theorem mask_add (s : Session) :
    mask d l fake (st.add s) = (mask d l fake st).add (blank d l fake st.sessions.length s) := by
  simp [mask, State.add, List.mapIdx_concat]
theorem mask_spoil (i : ℕ) : (mask d l fake (spoil G st i)).sessions = (spoil G (mask d l fake st) i).sessions := by
  refine List.ext_getElem? fun b => ?_
  rw [mask_get, spoil_get, spoil_get, mask_get]
  cases st.sessions[b]? <;> rfl
theorem of_mask {t : Session} (h : (mask d l fake st).sessions[a]? = some t) :
    ∃ s, st.sessions[a]? = some s ∧ t = blank d l fake a s := by
  rw [mask_get, Option.map_eq_some_iff] at h
  exact h.imp fun _ x => ⟨x.1, x.2.symm⟩
theorem to_mask {s : Session} (h : st.sessions[a]? = some s) :
    (mask d l fake st).sessions[a]? = some (blank d l fake a s) := by rw [mask_get, h]; rfl

theorem link_mask {a b : ℕ} : Link (mask d l fake st) a b ↔ Link st a b := by
  constructor
  · rintro ⟨s, t, e, hs, ht, r⟩
    obtain ⟨s, hs₀, rfl⟩ := of_mask hs
    obtain ⟨t, ht₀, rfl⟩ := of_mask ht
    exact ⟨s, t, e, hs₀, ht₀, r⟩
  · rintro ⟨s, t, e, hs, ht, r⟩
    exact ⟨_, _, e, to_mask hs, to_mask ht, r⟩
theorem matched_mask {a b : ℕ} : Matched (mask d l fake st) a b ↔ Matched st a b := by
  refine and_congr (or_congr link_mask link_mask) ⟨fun h b' s t hs ht p => h b' _ _ (to_mask hs) (to_mask ht) p,
    fun h b' s t hs ht p => ?_⟩
  obtain ⟨s, hs₀, rfl⟩ := of_mask hs
  obtain ⟨t, ht₀, rfl⟩ := of_mask ht
  exact h b' s t hs₀ ht₀ p
theorem fresh_mask : Fresh (mask d l fake st) ↔ Fresh st := by
  constructor
  · rintro ⟨a, s, ta, ⟨u, hu, cu⟩, hs, ns, p⟩
    obtain ⟨s, hs₀, rfl⟩ := of_mask hs
    obtain ⟨u, hu₀, rfl⟩ := of_mask hu
    refine ⟨a, s, ta, ⟨u, hu₀, cu⟩, hs₀, ns, fun t ht q => ?_⟩
    obtain ⟨b, hb⟩ := List.getElem?_of_mem ht
    exact p (blank d l fake b t) (List.mem_of_getElem? (to_mask hb)) q
  · rintro ⟨a, s, ta, ⟨u, hu, cu⟩, hs, ns, p⟩
    refine ⟨a, _, ta, ⟨_, to_mask hu, cu⟩, to_mask hs, ns, fun t ht q => ?_⟩
    obtain ⟨b, hb⟩ := List.getElem?_of_mem ht
    obtain ⟨t, hb₀, rfl⟩ := of_mask hb
    exact p t (List.mem_of_getElem? hb₀) q
theorem pair_mask : Pair d l (mask d l fake st) ↔ Pair d l st :=
  and_congr fresh_mask (and_congr link_mask (or_congr (and_congr_right fun _ => matched_mask)
    (and_congr_right fun _ => matched_mask)))
theorem alive_mask : Alive d l (mask d l fake st) → Alive d l st := fun h =>
  ⟨h.lt, fun _ hs => ⟨(h.dialer _ (to_mask hs)).1, (h.dialer _ (to_mask hs)).2.1, fun e he =>
      ⟨((h.dialer _ (to_mask hs)).2.2 e he).1, fun t ht =>
        ((h.dialer _ (to_mask hs)).2.2 e he).2 (blank d l fake l t) (to_mask ht)⟩⟩,
    fun _ ht => ⟨(h.listener _ (to_mask ht)).1, (h.listener _ (to_mask ht)).2.1,
      fun s hs => (h.listener _ (to_mask ht)).2.2 (blank d l fake d s) (to_mask hs)⟩, h.tested⟩

/-- What the early game holds at d and l. -/
structure Known (G : Setting) (d l : ℕ) (seed c : Bytes) (st : State) : Prop where
  dialer : ∀ s, st.sessions[d]? = some s → s.secret = seed ∧ s.ek = G.pub seed
  listener : ∀ t, st.sessions[l]? = some t → t.ct = some (G.enc (G.pub seed) c).1 ∧
    t.keys = some (G.kdf (G.enc (G.pub seed) c).2 (t.body (G.enc (G.pub seed) c).1 ++ t.ns))
def Rel (G : Setting) (d l : ℕ) (fake : Option Key) (seed c : Bytes) (st st' : State) : Prop :=
  st' = mask d l fake st ∧ Known G d l seed c st

theorem Rel.rush (h : Rel G d l fake seed c st st') {x y : Prop} (e : y ↔ x) :
    Rel G d l fake seed c { st with rushed := x } { st' with rushed := y } := by
  obtain ⟨rfl, k⟩ := h
  exact ⟨by rw [propext e]; rfl, k.1, k.2⟩
theorem exists_mask {P P' : Session → Prop} (h : ∀ a t, P' (blank d l fake a t) ↔ P t) :
    (∃ t ∈ (mask d l fake st).sessions, P' t) ↔ ∃ t ∈ st.sessions, P t := by
  constructor <;> rintro ⟨t, ht, p⟩ <;> obtain ⟨b, hb⟩ := List.getElem?_of_mem ht
  · obtain ⟨t, hb₀, rfl⟩ := of_mask hb
    exact ⟨t, List.mem_of_getElem? hb₀, (h b t).1 p⟩
  · exact ⟨_, List.mem_of_getElem? (to_mask hb), (h b t).2 p⟩

theorem Known.put {s s' : Session} (h : Known G d l seed c st) (hs : st.sessions[a]? = some s)
    (e1 : s'.secret = s.secret) (lt : Later s s') (e2 : a = l → s'.ct = s.ct ∧ s'.keys = s.keys) :
    Known G d l seed c (st.put a s') := by
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · rcases of_put hx with ⟨rfl, rfl⟩ | ⟨-, hx⟩
    · rw [e1, lt.ek]; exact h.dialer s hs
    · exact h.dialer x hx
  · rcases of_put hx with ⟨rfl, rfl⟩ | ⟨-, hx⟩
    · simpa only [(e2 rfl).1, (e2 rfl).2, Session.body, lt.dialer, lt.me, lt.peer, lt.ek, lt.ns] using h.listener s hs
    · exact h.listener x hx
theorem Known.add {s : Session} (h : Known G d l seed c st)
    (e1 : st.sessions.length = d → s.secret = seed ∧ s.ek = G.pub seed)
    (e2 : st.sessions.length = l → s.ct = some (G.enc (G.pub seed) c).1 ∧
      s.keys = some (G.kdf (G.enc (G.pub seed) c).2 (s.body (G.enc (G.pub seed) c).1 ++ s.ns))) :
    Known G d l seed c (st.add s) :=
  ⟨fun x hx => (of_add hx).elim (fun e => e.2 ▸ e1 e.1.symm) (h.dialer x),
    fun x hx => (of_add hx).elim (fun e => e.2 ▸ e2 e.1.symm) (h.listener x)⟩
theorem Known.spoil (h : Known G d l seed c st) (i : ℕ) (cor used) :
    Known G d l seed c { Channels.spoil G st i with corrupt := cor, used := used } := by
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩ <;>
    (have hx : (Channels.spoil G st i).sessions[_]? = some x := hx
     rw [spoil_get, Option.map_eq_some_iff] at hx
     obtain ⟨s, hs, rfl⟩ := hx)
  exacts [h.dialer s hs, h.listener s hs]

theorem add_at (e : st.sessions.length = a) (s : Session) : (st.add s).sessions[a]? = some s := e ▸ add_new s
abbrev Dead (d l : ℕ) (st : State) : Prop := ¬ Alive d l st
/-- What a dialer does once the signature has passed and its keys are k. -/
def closing (G : Setting) (st : State) (len a : ℕ) (s : Session) (ct confirm : Bytes) (k : Keys) :
    Keyed (Option Bytes × State) :=
  if G.opens ct ∧ confirm = k.1.1 then do
    let own ← call (KeyCall.sign s.owner (s.signed dialerLabel ct))
    pure (own.map fun x => wrap G (st.pks.getD s.owner []) x ++ k.2.1.1,
      st.put a { s with ct := some ct, keys := some k, ended := some len, accepted := True })
  else pure (none, st.put a { s with ct := some ct, keys := some k, ended := some len })
theorem closing_dead {len : ℕ} {s : Session} {ct confirm : Bytes} {k : Keys} (hs : st.sessions[d]? = some s)
    (h : l < len → ∃ t, st.sessions[l]? = some t ∧ t.ct ≠ some ct) :
    Leaves (fun r => Dead d l r.2) (closing G st len d s ct confirm k) := by
  have z : ∀ acc, Dead d l (st.put d { s with ct := some ct, keys := some k, ended := some len, accepted := acc }) := by
    intro acc y
    obtain ⟨h1, h2⟩ := (y.dialer _ (put_self _ hs)).2.2 len rfl
    obtain ⟨t, ht, ne⟩ := h h1
    exact ne (h2 t ((put_ne _ y.lt.ne').trans ht)).symm
  unfold closing; split
  · exact fun _ => z _
  · exact z _

theorem twin_step (ok : G.dec seed (G.enc (G.pub seed) c).1 = (G.enc (G.pub seed) c).2) (x : Call) (st st' : State)
    (h : Rel G d l fake seed c st st') :
    Twin (Rel G d l fake seed c) (Dead d l) (answer G n m call (given G d l (some seed) (some c)) fake x st)
      (answer G n m call (planted G d l (G.pub seed) (G.enc (G.pub seed) c).1 fake
        fun x => pure (G.kdf (G.enc (G.pub seed) c).2 x)) none x st') := by
  obtain ⟨rfl, kn⟩ := h
  by_cases al : Alive d l st
  swap
  · exact .dead (dead_stays _ _ _ _ _ al) (dead_stays _ _ _ _ _ fun y => al (alive_mask y))
  have stay : Twin (Rel G d l fake seed c) (Dead d l) (pure (none, st) : Keyed (Option Bytes × State))
      (pure (none, mask d l fake st)) := .ret _ ⟨rfl, kn⟩
  have ne : d ≠ l := al.lt.ne
  -- a reveal at d or l kills the pair
  have shown : ∀ {a : ℕ} {s : Session} {st : State}, st.sessions[a]? = some s → a = d ∨ a = l →
      Dead d l (st.put a { s with shown := True }) := by
    rintro a s st hs (rfl | rfl) y
    · exact (y.dialer _ (put_self _ hs)).2.1 trivial
    · exact (y.listener _ (put_self _ hs)).2.1 trivial
  have marked : ∀ {a : ℕ} {s}, st.sessions[a]? = some s → ¬ (a = d ∨ a = l) →
      Rel G d l fake seed c (st.put a { s with shown := True }) ((mask d l fake st).put a { s with shown := True }) :=
    fun hs o => ⟨by rw [mask_put, blank_other o],
      kn.put hs rfl ⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl, fun _ h => ⟨h, rfl, .rfl, .rfl⟩, fun _ => trivial⟩
        fun _ => ⟨rfl, rfl⟩⟩
  cases x with
  | draw => exact .ask _ fun r => .ret _ ⟨rfl, kn.1, kn.2⟩
  | other i ns msg =>
    simp only [answer]; split
    · exact stay
    · exact .ask _ fun r => .ret _ ⟨rfl, kn⟩
  | use i msg =>
    simp only [answer]
    by_cases hm : st.used.length < m
    · rw [if_pos hm, if_pos (show (mask d l fake st).used.length < m from hm)]
      exact .ask _ fun r => .ret _ ⟨by simp only [← mask_spoil]; rfl, kn.spoil _ _ _⟩
    · rw [if_neg hm, if_neg (show ¬ (mask d l fake st).used.length < m from hm)]; exact stay
  | corrupt i => exact .ask _ fun r => .ret _ ⟨by simp only [← mask_spoil]; rfl, kn.spoil _ _ _⟩
  | dial i ns peer =>
    simp only [answer, mask_length, show (mask d l fake st).pks = st.pks from rfl]
    split
    · split
      · by_cases e : st.sessions.length = d
        · simp only [given, planted, if_pos e, bind_eq, pure_eq, ret_bind]
          exact .ret _ ⟨by rw [mask_add]; simp [blank, e, Unsafe, Named, mask],
            kn.add (fun _ => ⟨rfl, rfl⟩) fun y => absurd (e.symm.trans y) ne⟩
        · simp only [given, planted, if_neg e, real, bind_eq, pure_eq, map_eq, sample_eq, draw_bind, ret_bind]
          refine .draw _ fun z => ?_
          by_cases e' : st.sessions.length = l
          · refine .dead (fun y => ?_) fun y => ?_
            · exact Bool.noConfusion (y.listener _ (add_at e' _)).1
            · exact Bool.noConfusion (y.listener _ (add_at (mask_length.trans e') _)).1
          · exact .ret _ ⟨by rw [mask_add, blank_other (not_or.2 ⟨e, e'⟩)]; rfl,
              kn.add (fun y => absurd y e) fun y => absurd y e'⟩
      · exact stay
    · exact stay
  | listen i ns peer ek =>
    simp only [answer, mask_length, show (mask d l fake st).pks = st.pks from rfl]
    split
    · split
      · by_cases e : st.sessions.length = l
        · by_cases ek' : ek = G.pub seed
          · subst ek'
            simp only [given, planted, e, and_self, if_true, bind_eq, pure_eq, map_eq, ret_bind, call_eq, ask_bind]
            refine .ask _ fun r => .ret _ ⟨by rw [mask_add]; simp [blank, e, Unsafe, Named, mask],
              kn.add (fun y => absurd (y.symm.trans e) ne) fun _ => ⟨rfl, rfl⟩⟩
          · obtain ⟨s, hs⟩ : ∃ s, st.sessions[d]? = some s := ⟨_, List.getElem?_eq_getElem (e ▸ al.lt)⟩
            refine .dead (leaves_bind (leaves_true _) fun _ _ => leaves_bind (leaves_true _) fun _ _ y => ek' ?_)
              (leaves_bind (leaves_true _) fun _ _ => leaves_bind (leaves_true _) fun _ _ y => ek' ?_)
            · exact ((y.listener _ (add_at e _)).2.2 _ (add_old _ hs)).2.2.2.symm.trans (kn.dialer s hs).2
            · exact ((y.listener _ (add_at (mask_length.trans e) _)).2.2 _
                (add_old _ (to_mask hs))).2.2.2.symm.trans (kn.dialer s hs).2
        · simp only [given, planted, e, false_and, if_false, real, bind_eq, pure_eq, map_eq, sample_eq, draw_bind,
            ret_bind, call_eq, ask_bind]
          refine .draw _ fun z => .ask _ fun r => ?_
          by_cases e' : st.sessions.length = d
          · refine .dead (fun y => ?_) fun y => ?_
            · exact Bool.noConfusion (y.dialer _ (add_at e' _)).1
            · exact Bool.noConfusion (y.dialer _ (add_at (mask_length.trans e') _)).1
          · exact .ret _ ⟨by rw [mask_add, blank_other (not_or.2 ⟨e', e⟩)]; rfl,
              kn.add (fun y => absurd y e') fun y => absurd y e⟩
      · exact stay
    · exact stay
  | revealState a =>
    simp only [answer, mask_get]
    cases hs : st.sessions[a]? with
    | none => exact stay
    | some s =>
      by_cases o : a = d ∨ a = l
      · exact .dead (shown hs o) (shown (to_mask hs) o)
      · simp only [Option.map_some, blank_other o]; exact .ret _ (marked hs o)
  | revealKey a =>
    simp only [answer, mask_get]
    cases hs : st.sessions[a]? with
    | none => exact stay
    | some s =>
      simp only [Option.map_some, show (blank d l fake a s).accepted = s.accepted from rfl]
      split
      · by_cases o : a = d ∨ a = l
        · exact .dead (shown hs o) (shown (to_mask hs) o)
        · simp only [blank_other o]; exact .ret _ (marked hs o)
      · exact stay
  | test a =>
    simp only [answer, mask_get]
    cases hs : st.sessions[a]? with
    | none => exact stay
    | some s =>
      simp only [Option.map_some, show (blank d l fake a s).accepted = s.accepted from rfl,
        show (mask d l fake st).tested = st.tested from rfl]
      split
      · by_cases o : a = d ∨ a = l
        · have : (blank d l fake a s).keys.map (fun k => ((none : Option Key).getD k.2.2).1) =
              s.keys.map fun k => (fake.getD k.2.2).1 := by simp [blank, o, Function.comp_def]
          rw [this]
          exact .ret _ ⟨rfl, kn.1, kn.2⟩
        · exact .dead (fun y => o (y.tested a rfl)) fun y => o (y.tested a rfl)
      · exact stay
  | ack a sig confirm =>
    simp only [answer, mask_get]
    cases hs : st.sessions[a]? with
    | none => exact stay
    | some s =>
      simp only [Option.map_some, show (blank d l fake a s).ct = s.ct from rfl]
      cases hc : s.ct with
      | none => exact stay
      | some ct =>
        cases hk : s.keys with
        | none =>
          have : (blank d l fake a s).keys = none := by simp [blank, hk]
          rw [this]; exact stay
        | some k =>
          obtain ⟨k', e1, e2⟩ : ∃ k', (blank d l fake a s).keys = some k' ∧ k'.2.1 = k.2.1 := by
            simp only [blank, hk]; split <;> exact ⟨_, rfl, rfl⟩
          simp only [e1, e2, mask_length, show (blank d l fake a s).dialer = s.dialer from rfl,
            show (blank d l fake a s).ended = s.ended from rfl]
          split
          · rename_i ho
            have fin : ∀ acc, Rel G d l fake seed c
                (st.put a { s with ended := some st.sessions.length, accepted := acc })
                ((mask d l fake st).put a { blank d l fake a s with ended := some st.sessions.length, accepted := acc }) :=
              fun _ => ⟨by rw [mask_put]; rfl, kn.put hs rfl
                ⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl, fun _ h => by simp [ho.2] at h, id⟩ fun _ => ⟨rfl, rfl⟩⟩
            simp only [hc, hk, e1, show (blank d l fake a s).ct = s.ct from rfl] at fin
            refine .ask _ fun _ => ?_
            by_cases v : Verifies G s.peer (s.signed dialerLabel ct) sig ∧ confirm = k.2.1.1
            · exact (if_pos v).symm ▸ (if_pos v).symm ▸ .ret _ ((fin True).rush
                (or_congr_right (and_congr_right fun _ => not_congr (exists_mask fun _ _ => .rfl))))
            · exact (if_neg v).symm ▸ (if_neg v).symm ▸ .ret _ (fin s.accepted)
          · exact stay
  | synAck a ct sig confirm =>
    simp only [answer, mask_get]
    cases hs : st.sessions[a]? with
    | none => exact stay
    | some s =>
      simp only [Option.map_some, mask_length, show (blank d l fake a s).dialer = s.dialer from rfl,
        show (blank d l fake a s).ended = s.ended from rfl]
      split
      swap
      · exact stay
      rename_i ho
      have al' : a ≠ l := fun e => by subst e; simpa [ho.1] using (al.listener s hs).1
      have fin : ∀ ct k acc, Rel G d l fake seed c
          (st.put a { s with ct := ct, keys := k, ended := some st.sessions.length, accepted := acc })
          ((mask d l fake st).put a
            (blank d l fake a { s with ct := ct, keys := k, ended := some st.sessions.length, accepted := acc })) :=
        fun _ _ _ => ⟨(mask_put _ _).symm, kn.put hs rfl
          ⟨rfl, rfl, rfl, rfl, rfl, fun h => by simp [ho.1] at h, fun _ h => by simp [ho.2] at h, id⟩
          fun e => absurd e al'⟩
      refine .ask _ fun _ => ?_
      by_cases v : ct.length = G.ctLen ∧ s.peer.length = s.me.length ∧ Verifies G s.peer (s.signed listenerLabel ct) sig
      swap
      · exact (if_neg v).symm ▸ (if_neg v).symm ▸ .ret _ (fin s.ct s.keys s.accepted)
      have tail : ∀ k k' : Keys, (blank d l fake a { s with keys := some k }).keys = some k' → k'.1 = k.1 → k'.2.1 = k.2.1 →
          Twin (Rel G d l fake seed c) (Dead d l) (closing G st st.sessions.length a s ct confirm k)
            (closing G (mask d l fake st) st.sessions.length a (blank d l fake a s) ct confirm k') := by
        intro k k' e0 e1 e2
        unfold closing
        rw [e1, e2, ← e0]
        split
        · exact .ask _ fun _ => .ret _ (fin _ _ _)
        · exact .ret _ (fin _ _ _)
      suffices key : Twin (Rel G d l fake seed c) (Dead d l)
          (closing G st st.sessions.length a s ct confirm (G.kdf (G.dec s.secret ct) (s.body ct ++ s.ns)))
          (closing G (mask d l fake st) st.sessions.length a (blank d l fake a s) ct confirm
            (if a = d then ((mask d l fake st).sessions[l]?.bind (·.keys)).getD Classical.ofNonempty
              else G.kdf (G.dec (blank d l fake a s).secret ct) (s.body ct ++ s.ns))) from
        (if_pos v).symm ▸ (if_pos v).symm ▸ key
      by_cases e : a = d
      swap
      · have o : ¬ (a = d ∨ a = l) := not_or.2 ⟨e, al'⟩
        rw [if_neg e]
        exact tail _ _ (by simp [blank, o]) (by simp [blank, o]) (by simp [blank, o])
      subst e
      by_cases good : ∃ t, st.sessions[l]? = some t ∧ t.ct = some ct
      · obtain ⟨t, ht, hct⟩ := good
        obtain ⟨k1, k2⟩ := kn.listener t ht
        cases hct.symm.trans k1
        obtain ⟨td, -, same⟩ := al.listener t ht
        obtain ⟨p1, p2, p3, p4⟩ := same s hs
        have eb : ∀ x, s.body x ++ s.ns = t.body x ++ t.ns := fun x => by simp [Session.body, ho.1, td, p1, p2, p3, p4]
        rw [if_pos rfl, to_mask ht, (kn.dialer s hs).1, ok, eb]
        exact tail _ _ (by simp [blank, k2]) (by simp [blank, k2]) (by simp [blank, k2])
      · have no : l < st.sessions.length → ∃ t, st.sessions[l]? = some t ∧ t.ct ≠ some ct := fun x =>
          ⟨_, List.getElem?_eq_getElem x, fun y => good ⟨_, List.getElem?_eq_getElem x, y⟩⟩
        exact .dead (closing_dead hs no) (closing_dead (to_mask hs) fun x =>
          (no x).elim fun t ht => ⟨_, to_mask ht.1, ht.2⟩)

end Channels
