import Sylvanite.Proof.Math.Tokens.DirMirror
/-! The client's rules, and their combination with a checking mirror, on the model. -/
namespace Sylvanite.Tok.Dir

theorem accept_some {d t w c} (h : accept d t w = some c) :
    c = ⟨d, t⟩ ∧ d.keys.length ≤ maxKeys ∧ spaced d.keys w = true ∧ Ordered d.keys := by
  simp only [accept] at h
  split_ifs at h with a
  exact ⟨(Option.some.inj h).symm, a⟩

/-! ### What `valid` and `current` return -/

theorem mem_valid {c k n e} : e ∈ valid c k n ↔ e ∈ c.listed.keys ∧ e.kind = k ∧ e.ValidAt n := by
  simp only [valid, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq]

theorem newer_false {keys e n} : newer keys e n = false ↔
    ∀ k ∈ keys, k.kind = e.kind → k.nb ≤ n → k ≠ e → k.nb < e.nb := by
  simp only [newer, List.any_eq_false, Bool.and_eq_true, decide_eq_true_eq]
  exact forall₂_congr fun k _ => ⟨fun h a b c => by by_contra x; exact h ⟨⟨c, by omega⟩, a, b⟩,
    fun h x => by have := h x.2.1 x.2.2 x.1.1; omega⟩

theorem current_some {c k n e} (h : current c k n = some e) : e ∈ valid c k n ∧ newer c.listed.keys e n = false := by
  simp only [current, Option.filter_eq_some_iff, Bool.not_eq_eq_eq_not, Bool.not_true] at h
  exact ⟨List.mem_of_mem_head? h.1, h.2⟩

theorem Ordered.ne {keys : List Entry} (o : Ordered keys) {a b} (x : a ∈ keys) (y : b ∈ keys) (k : a.kind = b.kind)
    (n : a ≠ b) : a.nb ≠ b.nb := by
  induction keys with
  | nil => cases x
  | cons z l ih =>
    obtain ⟨h1, h2⟩ := List.pairwise_cons.1 o
    rcases List.mem_cons.1 x with rfl | x' <;> rcases List.mem_cons.1 y with rfl | y'
    exacts [absurd rfl n, (h1 _ y' k).ne', (h1 _ x' k.symm).ne, ih h2 x' y']

/-- In an ordered list with no current key, every valid key has been overtaken. -/
theorem current_none {c k n y} (o : Ordered c.listed.keys) (h : current c k n = none) (hy : y ∈ valid c k n) :
    ∃ z ∈ c.listed.keys, z.kind = k ∧ y.nb < z.nb ∧ z.nb ≤ n := by
  rcases e : valid c k n with _ | ⟨x, l⟩
  · simp [e] at hy
  have p : Ordered (x :: l) := e ▸ o.sublist List.filter_sublist
  obtain ⟨mx, t, -⟩ := mem_valid.1 (e ▸ List.mem_cons_self : x ∈ valid c k n)
  have le : y.nb ≤ x.nb := by
    rcases List.mem_cons.1 (e ▸ hy) with rfl | m
    exacts [le_rfl, (List.rel_of_pairwise_cons p m (t.trans (mem_valid.1 hy).2.1.symm)).le]
  by_contra q
  have : newer c.listed.keys x n = false := newer_false.2 fun z hz a b ne => by
    have := o.ne hz mx a ne
    by_contra r; exact q ⟨z, hz, a.trans t, by omega, b⟩
  simp [current, e, this] at h

theorem current_newest {c k n e} (h : current c k n = some e) : e.kind = k ∧ Newest c.listed.keys n e := by
  obtain ⟨a, b⟩ := current_some h
  obtain ⟨m, t, v⟩ := mem_valid.1 a
  exact ⟨t, m, v, newer_false.1 b⟩

/-! ### With a checking mirror -/

theorem one_key {w h c c' k n n' e e'} (H : Hist w h) (s : Served h c.listed c.time) (s' : Served h c'.listed c'.time)
    (a : n < c.time + w) (a' : n' < c'.time + w) (hn : n ≤ n') (x : current c k n = some e)
    (x' : current c' k n' = some e') : e = e' ∨ (n < e'.nb ∧ e'.nb ≤ n') ∨ (n < e.na ∧ e.na ≤ n') := by
  obtain ⟨t, y⟩ := current_newest x
  obtain ⟨t', y'⟩ := current_newest x'
  have v := y.2.1
  have v' := y'.2.1
  unfold Entry.ValidAt at v v'
  by_cases p : n < e'.nb
  · exact .inr (.inl ⟨p, v'.1⟩)
  by_cases q : e.na ≤ n'
  · exact .inr (.inr ⟨v.2, q⟩)
  exact .inl (served_same H s s' a a' y y' (t.trans t'.symm) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩)

theorem served_rules {w h} (H : Hist w h) : Rules w fun e => ∃ m ∈ h, e ∈ m.served.keys := by
  rcases h with _ | ⟨m, h⟩
  · cases H
  refine (rules_of_spaced H.good.spaced).mono ?_
  rintro e ⟨x, hx, he⟩
  obtain ⟨p, q, E⟩ := List.append_of_mem hx
  exact Served.seen H (a := 0) ⟨p, x, q, E, rfl, by simp⟩ e he

theorem Served.mem {h d a} (s : Served h d a) : ∃ m ∈ h, m.served = d := by
  obtain ⟨p, m, q, rfl, e, -⟩ := s
  exact ⟨m, by simp, e⟩

theorem shipped_some {d w c} (h : shipped d w = some c) :
    c = ⟨d, 0⟩ ∧ d.keys.length ≤ maxKeys ∧ spaced d.keys w = true ∧ Ordered d.keys := accept_some h

/-! ### No refusal, one URI -/

theorem Ordered.nodup {keys} (o : Ordered keys) : keys.Nodup := o.imp fun h e => by subst e; exact absurd (h rfl) (lt_irrefl _)

theorem spaced_sub {keys seen w w'} (s : spaced seen w = true) (n : keys.Nodup) (i : ∀ e ∈ keys, e ∈ seen) (l : w' ≤ w) :
    spaced keys w' = true := by
  simp only [spaced, lasting, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at s ⊢
  refine ⟨List.Pairwise.imp_of_mem (fun {a b} x y ne => ?_) n, fun e he => ⟨⟨(max_le_max l le_rfl).trans (s.2 e (i e he)).1.1,
    ((List.subperm_of_subset n i).countP_le _).trans (s.2 e (i e he)).1.2⟩, ?_⟩⟩
  swap
  · have := (s.2 e (i e he)).2
    simp only [lingers, Bool.not_eq_eq_eq_not, Bool.not_true, List.any_eq_false] at this ⊢
    exact fun x hx => this x (i x hx)
  obtain ⟨p, r⟩ := s.1.ne (i a x) (i b y) ne
  simp only [clash, Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not]
  refine ⟨p, ?_⟩
  · by_cases z : a.kind = b.kind
    · have := r z; omega
    · exact .inl (.inl z)

theorem Hist.limit {w m h} (H : Hist w (m :: h)) : m.served.keys.length ≤ maxKeys := by
  cases H with
  | first e => simp only [Dir.first] at e; split_ifs at e with c; exact Option.some.inj e ▸ c.1
  | next _ e => simp only [Dir.next] at e; split_ifs at e with c; exact Option.some.inj e ▸ c.2.2.1

theorem Hist.at {w h m} (H : Hist w h) (i : m ∈ h) : ∃ q, Hist w (m :: q) :=
  let ⟨_, q, E⟩ := List.append_of_mem i; ⟨q, (E ▸ H).suffix⟩

theorem Hist.accepts {w w' h m t} (H : Hist w h) (i : m ∈ h) (l : w' ≤ w) : accept m.served t w' = some ⟨m.served, t⟩ :=
  let ⟨_, G⟩ := H.at i
  if_pos ⟨G.limit, spaced_sub G.good.spaced G.good.ord.nodup G.good.sub l, G.good.ord⟩

theorem next_uri {m m' : Mirror} {d now w} (h : next m d now w = some m') : d.uri = m.served.uri := by
  simp only [next] at h
  split_ifs at h with c
  exact Eq.symm (by tauto)

theorem Hist.uri {w h} (H : Hist w h) : ∃ u, ∀ m ∈ h, m.served.uri = u := by
  induction H with
  | first => exact ⟨_, by rintro _ (_ | ⟨_, ⟨⟩⟩); rfl⟩
  | next _ e ih =>
    obtain ⟨u, ih⟩ := ih
    refine ⟨u, fun x hx => (List.mem_cons.1 hx).elim (fun z => ?_) (ih x)⟩
    rw [z, (next_some e).1, next_uri e]; exact ih _ List.mem_cons_self

end Sylvanite.Tok.Dir
