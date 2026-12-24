import Pingo.Game.Inner.Ledger.Backed

/-! # Pingo: single use in a legal ledger

A signer binds, replies, opens, proves and responds once in a block, and one call closes a block on a message. -/
noncomputable section
namespace Pingo.Ledger
open Classical Finset Function
open Common Coin Relation
variable {Γ : Family} {C : Finset (Party Γ)} {T : Tapes Γ} {pick : Dig → Serial → Serial → Option Challenge} {l l' : Ledger Γ}
  {x y : Inner Γ} {a : x.Ans}

/-- Two calls of one kind are equal if neither is allowed after the other. -/
theorem Legal.same (h : Legal C l) (m : l.Has x) (m' : l.Has y)
    (k : ∀ (l₀ : Ledger Γ) T pick, l₀ <:+ l → Legal C l₀ → l₀.Allows C T pick x → l₀.Has y → x = y)
    (k' : ∀ (l₀ : Ledger Γ) T pick, l₀ <:+ l → Legal C l₀ → l₀.Allows C T pick y → l₀.Has x → x = y) : x = y := by
  obtain ⟨a, m⟩ := m; obtain ⟨b, m'⟩ := m'
  rcases h.two m m' with e | ⟨l₀, T, p, s, g, u, v⟩ | ⟨l₀, T, p, s, g, u, v⟩
  exacts [congrArg Sigma.fst e, k _ _ _ s g u ⟨_, v⟩, k' _ _ _ s g u ⟨_, v⟩]
/-- A value that an earlier ledger held is the value now. -/
theorem Legal.place_back (h : Legal C l') (s : l <:+ l') {ct y y'} (e : l.place ct = some y) (e' : l'.place ct = some y') : y = y' :=
  Option.some.inj ((h.place_later s e).symm.trans e')
/-- The pool and block of a content fix its layout. -/
theorem place_ext {ct ct' pid b L L'} (e : l.place ct = some (pid, b, L)) (e' : l.place ct' = some (pid, b, L')) : L = L' :=
  Option.some.inj ((place_layout e).symm.trans (place_layout e'))

section
variable (h : Legal C l)
include h
theorem Legal.bind_unique {ct ct' j y} (e : l.place ct = some y) (e' : l.place ct' = some y) (m : l.Has (.bind ct j))
    (m' : l.Has (.bind ct' j)) : ct = ct' := by
  have k {ct ct'} (e : l.place ct = some y) (e' : l.place ct' = some y) (l₀ : Ledger Γ) T pick (s : l₀ <:+ l) (g : Legal C l₀)
      (u : l₀.Allows C T pick (.bind ct j)) (v : l₀.Has (.bind ct' j)) : False := by
    obtain ⟨z, f, -, w⟩ := u; obtain ⟨z', f', -⟩ := g.backed v
    cases h.place_back s f e; cases h.place_back s f' e'; exact w _ f' v
  exact (Inner.bind.inj (h.same m m' (fun _ _ _ s g u v => (k e e' _ _ _ s g u v).elim)
    fun _ _ _ s g u v => (k e' e _ _ _ s g u v).elim)).1
theorem Legal.point_unique {v v' j pid} (e : l.listed v = some pid) (e' : l.listed v' = some pid) (m : l.Has (.point v j))
    (m' : l.Has (.point v' j)) : v = v' := by
  have k {v v'} (e : l.listed v = some pid) (e' : l.listed v' = some pid) (l₀ : Ledger Γ) T pick (s : l₀ <:+ l) (g : Legal C l₀)
      (u : l₀.Allows C T pick (.point v j)) (m : l₀.Has (.point v' j)) : False := by
    obtain ⟨z, f, -, w⟩ := u; obtain ⟨z', f', -⟩ := g.backed m
    cases (h.listed_later s f).symm.trans e; cases (h.listed_later s f').symm.trans e'; exact w _ f' m
  exact (Inner.point.inj (h.same m m' (fun _ _ _ s g u v => (k e e' _ _ _ s g u v).elim)
    fun _ _ _ s g u v => (k e' e _ _ _ s g u v).elim)).1
theorem Legal.reply_unique {ct j v v'} (m : l.Has (.reply ct j v)) (m' : l.Has (.reply ct j v')) : v = v' :=
  (Inner.reply.inj (h.same m m' (fun _ _ _ _ _ u w => (u.1 _ w).elim) fun _ _ _ _ _ u w => (u.1 _ w).elim)).2.2
theorem Legal.prove_unique {ct j k k'} (m : l.Has (.prove ct k j)) (m' : l.Has (.prove ct k' j)) : k = k' :=
  (Inner.prove.inj (h.same m m' (fun _ _ _ _ _ u w => (u.1 _ w).elim) fun _ _ _ _ _ u w => (u.1 _ w).elim)).2.1
/-- One reply for a place and block. -/
theorem Legal.reply_block {ct ct' j y v v'} (e : l.place ct = some y) (e' : l.place ct' = some y) (m : l.Has (.reply ct j v))
    (m' : l.Has (.reply ct' j v')) : ct = ct' ∧ v = v' := by
  cases h.bind_unique e e' (h.backed m).1 (h.backed m').1
  exact ⟨rfl, h.reply_unique m m'⟩
/-- One proof for a place and block. -/
theorem Legal.prove_block {ct ct' j y k k'} (e : l.place ct = some y) (e' : l.place ct' = some y) (m : l.Has (.prove ct k j))
    (m' : l.Has (.prove ct' k' j)) : ct = ct' ∧ k = k' := by
  cases h.bind_unique e e' (h.backed m).1 (h.backed m').1
  exact ⟨rfl, h.prove_unique m m'⟩
theorem Legal.opens_bind {ct j z} (m : l.Has (.opens ct j z)) : l.Has (.bind ct j) :=
  let ⟨⟨_, r⟩, _⟩ := h.backed m; (h.backed r).1
/-- One opening for a place and block. -/
theorem Legal.opens_block {ct ct' j y z z'} (e : l.place ct = some y) (e' : l.place ct' = some y) (m : l.Has (.opens ct j z))
    (m' : l.Has (.opens ct' j z')) : ct = ct' ∧ z = z' := by
  cases h.bind_unique e e' (h.opens_bind m) (h.opens_bind m')
  have k {z z'} (l₀ : Ledger Γ) T pick (u : l₀.Allows C T pick (.opens ct j z)) (v : l₀.Has (.opens ct j z')) : False :=
    let ⟨_, _, f, w, _⟩ := u; w ⟨_, _, _, f, v⟩
  exact ⟨rfl, (Inner.opens.inj (h.same m m' (fun _ _ _ _ _ u v => (k _ _ _ u v).elim) fun _ _ _ _ _ u v => (k _ _ _ u v).elim)).2.2⟩
/-- A place that is bound is honest. -/
theorem Legal.bind_honest {ct j y} (e : l.place ct = some y) (m : l.Has (.bind ct j)) : y.2.2.S j ∉ C := by
  obtain ⟨z, f, u⟩ := h.backed m; cases f.symm.trans e; exact u
/-- A place that has replied is active. -/
theorem Legal.reply_active {ct j y v} (e : l.place ct = some y) (m : l.Has (.reply ct j v)) : Γ.Active y.2.1 j := by
  obtain ⟨-, z, f, u, -⟩ := h.backed m; cases f.symm.trans e; exact u
/-- An opened place is honest and active, and it has the strings of all its attempts. -/
theorem Legal.of_opened {pid b j} (o : l.Opened pid b j) : l.Openable C pid b j ∧ l.Has (.commit pid b j) ∧
    l.Acts C pid b j fun L => ∀ k < L.size, l.twist pid b k j ≠ none := by
  obtain ⟨ct, L, z, e, m⟩ := o
  obtain ⟨⟨v, r⟩, y, f, u, -⟩ := h.backed m; cases f.symm.trans e
  obtain ⟨b', y, f, ac, tw, cm⟩ := h.backed r; cases f.symm.trans e
  obtain ⟨L', g, c, lt, -⟩ := h.backed cm; cases g.symm.trans (place_layout e)
  exact ⟨u, cm, L, g, c, lt, ac, tw⟩
/-- One call closes a block on a message. -/
theorem Legal.last_block {ct ct' j j' y z z'} (e : l.place ct = some y) (e' : l.place ct' = some y)
    (m : l.Has (.opens ct j (some z))) (m' : l.Has (.opens ct' j' (some z'))) : ct = ct' ∧ j = j' ∧ z = z' := by
  have k {ct ct' j j' z z'} (e : l.place ct = some y) (e' : l.place ct' = some y) (l₀ : Ledger Γ) T pick (s : l₀ <:+ l) (g : Legal C l₀)
      (u : l₀.Allows C T pick (.opens ct j (some z))) (v : l₀.Has (.opens ct' j' (some z'))) : False := by
    obtain ⟨⟨_, r⟩, w, f, n, -⟩ := u; obtain ⟨-, w', f', -, q⟩ := g.backed v
    cases h.place_back s f e; cases h.place_back s f' e'
    exact n (((q rfl).2 j (g.bind_honest f (g.backed r).1)).2 (g.reply_active f r))
  have := h.same m m' (fun _ _ _ s g u v => (k e e' _ _ _ s g u v).elim) fun _ _ _ s g u v => (k e' e _ _ _ s g u v).elim
  cases this; exact ⟨rfl, rfl, rfl⟩
theorem Legal.own_prove {pid b ct k j z} (o : l.Own pid b ct k j z) : l.Has (.prove ct k j) := ⟨_, proved_mem o.2.2.1⟩
/-- One response for a place and block. -/
theorem Legal.respond_block {vw vw' j s s' y} (f : l.scene vw = some s) (f' : l.scene vw' = some s') (e : l.place s.ct = some y)
    (e' : l.place s'.ct = some y) (m : l.Has (.respond vw j)) (m' : l.Has (.respond vw' j)) : vw = vw' := by
  have c : s.ct = s'.ct := by
    obtain ⟨_, g, _, _, _, _, o⟩ := h.backed m; obtain ⟨_, g', _, _, _, _, o'⟩ := h.backed m'
    cases g.symm.trans f; cases g'.symm.trans f'
    exact (h.prove_block e e' (h.own_prove o) (h.own_prove o')).1
  have k {vw vw' s s'} (f : l.scene vw = some s) (f' : l.scene vw' = some s') (c : s.ct = s'.ct) (l₀ : Ledger Γ) T pick (t : l₀ <:+ l)
      (g : Legal C l₀) (u : l₀.Allows C T pick (.respond vw j)) (v : l₀.Has (.respond vw' j)) : False := by
    obtain ⟨_, p, w, -⟩ := u; obtain ⟨_, p', -⟩ := g.backed v
    cases (h.scene_later t p).symm.trans f; cases (h.scene_later t p').symm.trans f'; exact w _ _ p' c.symm v
  exact (Inner.respond.inj (h.same m m' (fun _ _ _ t g u v => (k f f' c _ _ _ t g u v).elim)
    fun _ _ _ t g u v => (k f' f c.symm _ _ _ t g u v).elim)).1
theorem Legal.folded_length (ct j) : (l.folded ct j).length ≤ 9 := by
  induction h with
  | nil => simp
  | @cons l x T pick a _ u ih =>
    cases x <;> try exact ih
    rw [folded_hit]; split_ifs with q
    · cases q; simpa using u.2.1
    · exact ih
theorem Legal.folded_weighed {ct j} (e : l.weighed ct j = none) : l.folded ct j = [] :=
  folded_eq_nil.2 fun _ m => (h.backed m).1 e
theorem Legal.weighed_proved {ct j} (e : l.proved ct j = none) : l.weighed ct j = none :=
  weighed_eq_none.2 fun _ m => h.backed m e
/-- Each call that is made once has at most one entry. -/
theorem Legal.count_once (o : x.Once) : (l.countP fun e => e.1 = x) ≤ 1 := by
  induction h with
  | nil => simp
  | @cons l y T pick a g u ih =>
    rw [List.countP_cons]; split_ifs with q
    · cases of_decide_eq_true q
      rw [List.countP_eq_zero.2]
      rintro ⟨z, b⟩ m w
      obtain rfl : z = y := of_decide_eq_true w
      exact u.fresh g o ⟨b, m⟩
    · exact ih
end

/-! ## The properties under a new entry -/
theorem Allows.opened_iff (u : l.Allows C T pick x) (h : Legal C l) {pid b j} : Opened (⟨x, a⟩ :: l) pid b j ↔
    l.Opened pid b j ∨ ∃ ct L z, x = .opens ct j z ∧ l.place ct = some (pid, b, L) := by
  have g := h.cons a u; have s := List.suffix_cons (⟨x, a⟩ : Σ x : Inner Γ, x.Ans) l
  refine ⟨fun ⟨ct, L, z, e, m⟩ => (has_cons.1 m).symm.imp (fun m => ?_) ?_, fun v => v.elim (g.opened_later s) ?_⟩
  · obtain ⟨-, y, f, -⟩ := h.backed m; cases g.place_back s f e; exact ⟨ct, L, z, f, m⟩
  · rintro rfl; exact ⟨ct, L, z, rfl, by simpa using e⟩
  · rintro ⟨ct, L, z, rfl, e⟩; exact ⟨ct, L, z, u.place e, by simp⟩
theorem Allows.tossedList_iff (u : l.Allows C T pick x) (h : Legal C l) {lst} : Tossed C (⟨x, a⟩ :: l) lst ↔
    l.Tossed C lst ∨ ∃ L j, x = .point lst j ∧ (l.listed lst).bind l.layout = some L ∧ j ∉ L.star C := by
  have g := h.cons a u; have s := List.suffix_cons (⟨x, a⟩ : Σ x : Inner Γ, x.Ans) l
  refine ⟨fun ⟨p, L, j, e, e', c, m⟩ => (has_cons.1 m).symm.imp (fun m => ?_) ?_, fun v => v.elim (g.tossedList_later s) ?_⟩
  · obtain ⟨_, f, _, f', -⟩ := h.backed m
    cases (u.listed (a := a) f).symm.trans e; cases (u.layout (a := a) f').symm.trans e'; exact ⟨_, _, j, f, f', c, m⟩
  · rintro rfl; exact ⟨L, j, rfl, by simp_all, c⟩
  · rintro ⟨L, j, rfl, e, c⟩
    obtain ⟨p, f, f'⟩ := Option.bind_eq_some_iff.1 e
    exact ⟨p, L, j, u.listed f, u.layout f', c, by simp⟩
theorem closes_cons {L vw j p} : Closes C (⟨x, a⟩ :: l) L vw j p ↔ ∀ q, L.S q ∉ C → q ≠ j → x = .part vw q p ∨ l.Has (.part vw q p) := by
  simp only [Closes, has_cons, eq_comm]
end Pingo.Ledger
