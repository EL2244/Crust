import Sylvanite.Proof.Math.Tokens.DirModel
/-! What a checking mirror guarantees, on the model. -/
namespace Sylvanite.Tok.Dir

/-- The states of one mirror, newest first. -/
inductive Hist (w : ℕ) : List Mirror → Prop
  | first {d now m} : first d now w = some m → Hist w [m]
  | next {m h d now m'} : Hist w (m :: h) → next m d now w = some m' → Hist w (m' :: m :: h)

theorem mem_union {l k : List Entry} {e} : e ∈ union l k ↔ e ∈ l ∨ e ∈ k := by
  simp only [union, List.mem_append, List.mem_filter, decide_eq_true_eq]; tauto

theorem next_some {m m' : Mirror} {d now w} (h : next m d now w = some m') :
    m'.served = d ∧ m'.time = now ∧ m'.seen = union m.seen d.keys ∧
    m'.dropped = union m.dropped (gone m.served.keys d.keys 0) ∧ m.time ≤ now ∧
    Ordered d.keys ∧ spaced m'.seen w = true ∧ early d.keys m.seen m.served.keys (now + w + maxAge) 0 = false ∧
    behind d.keys m'.dropped = false ∧ gone m.served.keys d.keys now = [] := by
  simp only [next] at h
  split_ifs at h with c
  obtain rfl := Option.some.inj h
  simp only [Bool.not_eq_eq_eq_not, Bool.not_true] at c
  tauto

/-- What holds of the newest state. -/
structure Good (w : ℕ) (m : Mirror) : Prop where
  sub : ∀ e ∈ m.served.keys, e ∈ m.seen
  ord : Ordered m.served.keys
  spaced : spaced m.seen w = true
  behind : behind m.served.keys m.dropped = false

theorem Hist.good {w m h} (H : Hist w (m :: h)) : Good w m := by
  cases H with
  | first e =>
    simp only [Dir.first] at e
    split_ifs at e with c
    obtain rfl := Option.some.inj e
    exact ⟨fun _ h => h, c.2.1, c.2.2.1, rfl⟩
  | next _ e =>
    obtain ⟨a, -, b, -, -, c, d, -, f, -⟩ := next_some e
    exact ⟨fun x hx => b ▸ mem_union.2 (.inr (a ▸ hx)), a ▸ c, d, a ▸ f⟩

theorem Hist.suffix {w pre m post} (H : Hist w (pre ++ m :: post)) : Hist w (m :: post) := by
  induction pre with
  | nil => exact H
  | cons x pre ih =>
    apply ih
    obtain ⟨p, ps, ep⟩ : ∃ p ps, pre ++ m :: post = p :: ps := by cases pre <;> simp
    rw [List.cons_append, ep] at H
    cases H with
    | next H => exact ep ▸ H

/-- How a later state `m'` relates to an earlier state `m`, if every version after `m` came at `x - maxAge` or later. -/
structure After (w x : ℕ) (m m' : Mirror) : Prop where
  seen : ∀ e ∈ m.seen, e ∈ m'.seen
  notice : ∀ e ∈ m'.served.keys, 0 < e.na → hasKind m.seen e.kind → e ∈ m.served.keys ∨ x + w ≤ e.nb
  drop : ∀ e ∈ m.served.keys, 0 < e.na → e.nb < x + w → e ∈ m'.served.keys ∨ e ∈ m'.dropped

theorem Hist.after {w x pre m post m' rest} (H : Hist w (pre ++ m :: post)) (hx : ∀ y ∈ pre, x ≤ y.time + maxAge)
    (e : pre ++ m :: post = m' :: rest) : After w x m m' := by
  induction pre generalizing m' rest with
  | nil => obtain ⟨rfl, -⟩ := List.cons.inj e; exact ⟨fun _ h => h, fun _ h _ _ => .inl h, fun _ h _ _ => .inl h⟩
  | cons y pre ih =>
    obtain ⟨rfl, -⟩ := List.cons.inj e
    have hy := hx y (by simp)
    obtain ⟨p, ps, ep⟩ : ∃ p ps, pre ++ m :: post = p :: ps := by cases pre <;> simp
    rw [List.cons_append, ep] at H
    cases H with
    | next H e' =>
    have A := ih (ep ▸ H) (fun z hz => hx z (by simp [hz])) ep
    obtain ⟨a, t, b, dr, -, -, -, ea, -⟩ := next_some e'
    refine ⟨fun k hk => b ▸ mem_union.2 (.inl (A.seen k hk)), fun k hk h0 hs => ?_, fun k hk h0 hb => ?_⟩
    · by_cases hp : k ∈ p.served.keys
      · exact A.notice k hp h0 hs
      · right
        have hs' : hasKind p.seen k.kind = true := by
          simp only [hasKind, List.any_eq_true] at hs ⊢
          obtain ⟨z, hz, hk⟩ := hs
          exact ⟨z, A.seen z hz, hk⟩
        have := List.any_eq_false.1 ea k (a ▸ hk)
        simp [hs', hp, h0] at this
        omega
    · rw [dr, mem_union, a]
      rcases A.drop k hk h0 hb with hp | hp
      · by_cases hd : k ∈ y.served.keys
        · exact .inl (a ▸ hd)
        · refine .inr (.inr ?_)
          simp only [gone, List.mem_filter, hp, true_and, Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨a ▸ hd, h0⟩
      · exact .inr (.inl hp)

/-- Valid at `n`, and the newest key of its type in the list that has started. -/
def Newest (keys : List Entry) (n : ℕ) (e : Entry) : Prop :=
  e ∈ keys ∧ e.ValidAt n ∧ ∀ k ∈ keys, k.kind = e.kind → k.nb ≤ n → k ≠ e → k.nb < e.nb

theorem After.same {w x m m' n n' e e'} (A : After w x m m') (G : Good w m) (G' : Good w m') (hn : n < x + w)
    (h : Newest m.served.keys n e) (h' : Newest m'.served.keys n' e') (hk : e.kind = e'.kind)
    (v : e.ValidAt n') (v' : e'.ValidAt n) : e = e' := by
  by_contra ne
  obtain ⟨m1, v1, x1⟩ := h
  obtain ⟨m2, v2, x2⟩ := h'
  unfold Entry.ValidAt at *
  have hs : hasKind m.seen e'.kind = true := List.any_eq_true.2 ⟨e, G.sub e m1, by simpa using hk⟩
  have lt : e'.nb < e.nb := by
    rcases A.notice e' m2 (by omega) hs with h | h
    · exact x1 e' h hk.symm v'.1 (Ne.symm ne)
    · omega
  rcases A.drop e m1 (by omega) (by omega) with h | h
  · have := x2 e h hk v.1 ne; omega
  · have := List.any_eq_false.1 G'.behind e h
    simp only [List.any_eq_true, not_exists, not_and, Bool.and_eq_true, decide_eq_true_eq] at this
    exact this e' m2 ⟨hk.symm, lt⟩ (by omega)

/-- `d` is a version of the history, and every later version came at `a - maxAge` or later. -/
def Served (h : List Mirror) (d : Directory) (a : ℕ) : Prop :=
  ∃ pre m post, h = pre ++ m :: post ∧ m.served = d ∧ ∀ y ∈ pre, a ≤ y.time + maxAge

theorem served_same {w h d d' a a' n n' e e'} (H : Hist w h) (s : Served h d a) (s' : Served h d' a')
    (hn : n < a + w) (hn' : n' < a' + w) (x : Newest d.keys n e) (x' : Newest d'.keys n' e') (hk : e.kind = e'.kind)
    (v : e.ValidAt n') (v' : e'.ValidAt n) : e = e' := by
  obtain ⟨p, m, q, rfl, rfl, t⟩ := s
  obtain ⟨p', m', q', E, rfl, t'⟩ := s'
  have G := H.suffix.good
  have G' := (E ▸ H).suffix.good
  rcases List.append_eq_append_iff.1 E with ⟨r, rfl, E'⟩ | ⟨r, rfl, E'⟩
  · have H' : Hist w (r ++ m' :: q') := E' ▸ H.suffix
    exact ((H'.after (fun y hy => t' y (by simp [hy])) E'.symm).same G' G hn' x' x hk.symm v' v).symm
  · have H' : Hist w (r ++ m :: q) := E' ▸ (E ▸ H).suffix
    exact (H'.after (fun y hy => t y (by simp [hy])) E'.symm).same G G' hn x x' hk v v'

/-- Every version's keys are among those that the newest state has seen. -/
theorem Served.seen {w m h d a} (H : Hist w (m :: h)) (s : Served (m :: h) d a) : ∀ e ∈ d.keys, e ∈ m.seen := by
  obtain ⟨p, m', q, E, rfl, t⟩ := s
  exact fun e he => ((E ▸ H).after t E.symm).seen e ((E ▸ H).suffix.good.sub e he)

/-! ### Spaced lists -/

theorem clash_symm_of (gap : ℕ) (a b : Entry) (h : clash gap a b = false) :
    a.key ≠ b.key ∧
      (a.kind = b.kind → b.nb + gap ≤ a.nb ∨ a.nb + gap ≤ b.nb) := by
  simp only [clash, Bool.or_eq_false_iff, decide_eq_false_iff_not, Bool.and_eq_false_iff] at h
  refine ⟨h.1, fun e => ?_⟩
  · rcases h.2 with (h | h) | h
    · exact absurd e h
    · omega
    · omega

theorem Apart.ne {gap keys a b} (h : Apart gap keys) (ha : a ∈ keys) (hb : b ∈ keys) (ne : a ≠ b) :
    a.key ≠ b.key ∧
      (a.kind = b.kind → b.nb + gap ≤ a.nb ∨ a.nb + gap ≤ b.nb) := by
  induction keys with
  | nil => cases ha
  | cons k keys ih =>
    obtain ⟨h1, h2⟩ := List.pairwise_cons.1 h
    rcases List.mem_cons.1 ha with rfl | ha' <;> rcases List.mem_cons.1 hb with rfl | hb'
    · exact absurd rfl ne
    · exact clash_symm_of _ _ _ (h1 _ hb')
    · obtain ⟨p, r⟩ := clash_symm_of _ _ _ (h1 _ ha')
      exact ⟨p.symm, fun e => (r e.symm).symm⟩
    · exact ih h2 ha' hb'

/-- The rules of SPEC 11 on a set of entries. -/
structure Rules (w : ℕ) (S : Entry → Prop) : Prop where
  /-- A key occurs in one entry only. -/
  kid : ∀ a b, S a → S b → a.key = b.key → a = b
  gap : ∀ a b, S a → S b → a.kind = b.kind → a ≠ b → b.nb + max w 1 ≤ a.nb ∨ a.nb + max w 1 ≤ b.nb
  long : ∀ a, S a → max w 1 ≤ a.na - a.nb
  two : ∀ a b c t, S a → S b → S c → a.kind = b.kind → b.kind = c.kind → a.ValidAt t → b.ValidAt t → c.ValidAt t →
    a = b ∨ b = c ∨ a = c
  tail : ∀ a b, S a → S b → a.kind = b.kind → a.nb < b.nb → a.na ≤ b.nb + tail

theorem Rules.mono {w} {S T : Entry → Prop} (h : Rules w S) (s : ∀ e, T e → S e) : Rules w T :=
  ⟨fun a b x y => h.kid a b (s _ x) (s _ y),
    fun a b x y => h.gap a b (s _ x) (s _ y), fun a x => h.long a (s _ x),
    fun a b c t x y z => h.two a b c t (s _ x) (s _ y) (s _ z), fun a b x y => h.tail a b (s _ x) (s _ y)⟩

theorem three_le {l : List Entry} {p : Entry → Bool} {a b c} (ha : a ∈ l) (hb : b ∈ l) (hc : c ∈ l)
    (pa : p a) (pb : p b) (pc : p c) (ab : a ≠ b) (bc : b ≠ c) (ac : a ≠ c) : 3 ≤ l.countP p := by
  rw [List.countP_eq_length_filter]
  exact (List.subperm_of_subset (l₁ := [a, b, c]) (by simp [ab, bc, ac]) (by simp [*])).length_le

theorem rules_of_spaced {keys w} (h : spaced keys w = true) : Rules w (· ∈ keys) := by
  simp only [spaced, lasting, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨A, L⟩ := h
  refine ⟨fun a b x y e => by_contra fun n => (A.ne x y n).1 e,
    fun a b x y e n => (A.ne x y n).2 e, fun a x => (L a x).1.1, fun a b c t x y z ab bc va vb vc => ?_,
    fun a b x y k l => by
      have := List.any_eq_false.1 (by simpa using (L a x).2 : lingers keys a = false) b y
      simp [k, l] at this; omega⟩
  by_contra n
  push Not at n
  have key : ∀ m ∈ keys, m.kind = a.kind → m.nb ≤ t → a.nb ≤ m.nb → b.nb ≤ m.nb → c.nb ≤ m.nb → False := by
    intro m hm k mt h1 h2 h3
    have := three_le (p := fun e => e.kind = m.kind && decide (e.ValidAt m.nb)) x y z
      (by simp [Entry.ValidAt, k, h1]; exact mt.trans_lt va.2) (by simp [Entry.ValidAt, k, ab, h2]; exact mt.trans_lt vb.2)
      (by simp [Entry.ValidAt, k, ab, bc, h3]; exact mt.trans_lt vc.2) n.1 n.2.1 n.2.2
    have := (L m hm).1.2
    unfold together at this
    omega
  rcases le_total a.nb b.nb with h1 | h1 <;> rcases le_total b.nb c.nb with h2 | h2 <;>
    rcases le_total a.nb c.nb with h3 | h3
  all_goals first
    | exact key a x rfl va.1 le_rfl (by omega) (by omega)
    | exact key b y ab.symm vb.1 (by omega) le_rfl (by omega)
    | exact key c z (ab.trans bc).symm vc.1 (by omega) (by omega) le_rfl

end Sylvanite.Tok.Dir
