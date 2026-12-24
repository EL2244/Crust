import Ml87.Glaze.Centred.Game.Proof.Sessions.StepsSane
-- A copy of `Glaze.Centred.Game.Proof.Sessions.StepsFrame` at the constants of ML-DSA-87.
/-! # Sessions: what a move leaves in place -/
noncomputable section
namespace Glaze.Game.Sess
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
variable {Γ : Setting} {B : Order Γ} {U : PieceSet Γ.ρ} {Z : ℝ} {j : Party Γ.ρ} {g : Bytes → Out} {N : Test.Counts} {k : Public}
  {t t' : Top Γ} {s s' : Sim Γ} {c c' : Core U Z} {id : B32} {p p' : Pool Γ}

theorem hidden_in (hT : ∀ t, Γ.ρ.T - 1 < (Γ.row t).T') {S : Finset (Party Γ.ρ)} (h : #S = (Γ.row B.row).T') : (S \ U.1).Nonempty := by
  rw [nonempty_iff_ne_empty, Ne, sdiff_eq_empty_iff_subset]
  intro e; have := card_le_card e; rw [U.2, h] at this; exact absurd (hT _) this.not_gt
theorem joins_mono {w w' : Log (scheme Γ)} (h : ∀ e ∈ w.events, e ∈ w'.events) : joins w ⊆ joins w' := fun x hx => by
  simp only [joins, List.mem_toFinset, List.mem_filterMap] at hx ⊢
  exact hx.imp fun e he => ⟨h e he.1, he.2⟩
theorem answers_mono {w w' : Log (scheme Γ)} (h : ∀ e ∈ w.events, e ∈ w'.events) : answers w ⊆ answers w' := fun x hx => by
  simp only [answers, List.mem_toFinset, List.mem_filterMap] at hx ⊢
  exact hx.imp fun e he => ⟨h e he.1, he.2⟩
theorem Approved.mono {w w' : Log (scheme Γ)} (h : ∀ e ∈ w.events, e ∈ w'.events) {m} (a : Approved k w m) : Approved k w' m :=
  let ⟨i, run, r, ⟨o, n, e⟩, h'⟩ := a; ⟨i, run, r, ⟨o, n, h _ e⟩, h'⟩

/-- The pool `q'` comes after `q`: what was set stays. -/
structure Follows (q q' : Pool Γ) : Prop where
  set : q'.set = q.set
  order : q'.order = q.order
  tag : q.tag ≠ none → q'.tag = q.tag ∧ q'.entries = q.entries
  twists : ∀ n, q.twists n ≠ none → q'.twists n = q.twists n
  shares : ∀ n, q.shares n ≠ none → q'.shares n = q.shares n
  proved : ∀ x, q.proved x ≠ none → q'.proved x ≠ none
theorem Follows.refl (q : Pool Γ) : Follows q q := ⟨rfl, rfl, fun _ => ⟨rfl, rfl⟩, fun _ _ => rfl, fun _ _ => rfl, fun _ h => h⟩
/-- A later pool has the set and the order of the earlier one by its form. -/
theorem Follows.form (A : Follows p p') : ∃ J E T tw sh pr, p' = { p with joined := J, entries := E, tag := T, twists := tw, shares := sh, proved := pr } :=
  ⟨p'.joined, p'.entries, p'.tag, p'.twists, p'.shares, p'.proved, by rw [← A.set, ← A.order]⟩
/-- A move that makes, opens, scores and releases nothing. -/
structure Frame (t : Top Γ) (s : Sim Γ) (c : Core U Z) (t' : Top Γ) (s' : Sim Γ) (c' : Core U Z) : Prop where
  pub : t'.1.pub = t.1.pub
  events : ∀ e ∈ t.1.events, e ∈ t'.1.events
  used : ∀ id b i, stageOf t id b i = some .used → stageOf t' id b i = some .used
  busy : ∀ id b i, (∃ x ∈ stageOf t id b i, x ≠ .fresh) → ∃ x ∈ stageOf t' id b i, x ≠ .fresh
  table : ∀ z v, s.table z = some v → s'.table z = some v
  seeds : ∀ id b i v l sd, s.view (id, b, i) = some v → s'.table (.padCommit id l b sd) = some (v.cms l) →
    ∃ sd', s.table (.padCommit id l b sd') = some (v.cms l)
  made : s'.made = s.made
  view : s'.view = s.view
  closed : s'.closed = s.closed
  sent : s'.sent = s.sent
  bare : s'.bare = s.bare
  base : ∀ id, s.base id ≠ none → s'.base id = s.base id
  next : s.next ≤ s'.next
  slots : ∀ a, c.1.1 a ≠ none → c'.1.1 a = c.1.1 a
  count : c'.1.2 = c.1.2 ∧ c'.2 = c.2
  pools : ∀ id, ∀ q ∈ s.pools id, ∃ q' ∈ s'.pools id, Follows q q'

/-! ## Facts on sane states -/
/-- A block that was made lies in a pool with a tag, at a hidden member. -/
theorem Sane.made_tag (H : Sane U Z j g N k t s c) {b i} (h : s.made (id, b, i) ≠ none) (hp : p ∈ s.pools id) :
    p.tag ≠ none ∧ i ∉ U.1 ∧ i ∈ p.joined ∧ b < p.order.blocks ∧ ∀ n < p.order.K, p.twists (p.order.number b n) ≠ none := by
  obtain ⟨⟨x, hx, ne⟩, q, hq, tw⟩ := H.made id b i h
  obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 hx
  obtain ⟨hi, q', hq', -, -, e, st⟩ := H.ledgers i id y hy
  obtain rfl := Option.mem_unique hq hp
  obtain rfl := Option.mem_unique hq' hp
  have := (st b).2 ne
  exact ⟨e this.1 ▸ this.1, hi, ((H.pools id _ hp).hidden i hi).2.2 (by simp [hy]), this.2, tw⟩
theorem Sane.view_made (H : Sane U Z j g N k t s c) {b i} (h : s.view (id, b, i) ≠ none) : s.made (id, b, i) ≠ none := by
  obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 h
  obtain ⟨-, x, sd, e, -⟩ := H.view id b i v hv
  simp [e]
theorem Sane.sent_view (H : Sane U Z j g N k t s c) (hp : p ∈ s.pools id) {b i n} (hn : n < p.order.K)
    (h : s.sent (id, p.order.number b n) i ≠ none) : s.view (id, b, i) ≠ none := by
  obtain ⟨q, hq, b', n', e, h⟩ := H.sent id _ i h
  obtain rfl := Option.mem_unique hp hq
  rwa [(number_inj hn e.2 e.1).1]
theorem Sane.made_pool (H : Sane U Z j g N k t s c) {b i} (h : s.made (id, b, i) ≠ none) : s.pools id ≠ none := by
  obtain ⟨-, q, hq, -⟩ := H.made id b i h; simp [show s.pools id = some q from hq]
theorem Sane.next_le (H : Sane U Z j g N k t s c) : s.next ≤ N.a :=
  let ⟨⟨_, h, e, _⟩, b⟩ := H.next; e ▸ (sum_le_sum_of_subset h).trans b

/-! ## The parts of the invariant along a frame -/
namespace Frame
variable (F : Frame t s c t' s' c')
include F
theorem slot (hb : s.base id ≠ none) {n z} (h : z ∈ slotAt s c id n) : z ∈ slotAt s' c' id n := by
  have e : s'.place id n = s.place id n := by simp only [Sim.place, F.base id hb]
  have h' : c.1.1 (s.place id n) = some z := h
  show c'.1.1 _ = _
  rw [e, F.slots _ (by simp [h']), h']
theorem bound (A : Follows p p') (ht : p.tag ≠ none) {b i v ct} (h : Bound g k s id p b i v ct) : Bound g k s' id p' b i v ct := by
  refine ⟨F.view ▸ h.1, F.table _ _ ?_⟩
  have key (T : Option Dig) (S : Finset (Party Γ.ρ)) (e : T = p.tag) (e' : S = p.set) : s.table (.content id (T.getD 0) b
      (muOf g k.pk v.msg) (fun l => if l ∈ S then some (v.cms l) else none) v.sums) = some ct := by subst e e'; exact h.2
  exact key _ _ (A.tag ht).1 A.set
theorem wasSent (hb : s.base id ≠ none) {n i ch o} (h : Sent s c id n i ch o) : Sent s' c' id n i ch o :=
  let ⟨h, z, hz, e⟩ := h; ⟨F.sent ▸ h, z, F.slot hb hz, e⟩
theorem stage (A : Follows p p') {b i st} (ht : st ≠ .fresh → p.tag ≠ none ∧ s.base id ≠ none)
    (hp : ∀ n < p.order.K, ∀ ct ch x, p.proved (p.order.number b n, i, ct, ch, x) = none → p'.proved (p.order.number b n, i, ct, ch, x) = none)
    (h : StageOk g k s c id p b i st) : StageOk g k s' c' id p' b i st := by
  obtain ⟨J, E, T, tw, sh, pr, rfl⟩ := A.form
  cases st with
  | fresh => exact (congrFun F.made _).trans h
  | committed cm => simpa only [StageOk, F.made, F.view] using h
  | bound v ct => exact ⟨F.bound A (ht nofun).1 h.1, F.sent ▸ h.2⟩
  | scored ct picks o =>
    refine ⟨h.1.imp fun _ => F.bound A (ht nofun).1, fun n hn => ?_, fun n hn ct' ch x => hp _ hn _ _ _ (h.2.2.1 n hn ct' ch x), h.2.2.2⟩
    have := h.2.1 n hn
    cases e : picks n <;> rw [e] at this
    · exact F.sent ▸ this
    · exact F.wasSent (ht nofun).2 this
  | proved ct n ch os =>
    exact ⟨h.1.imp fun _ => F.bound A (ht nofun).1, F.wasSent (ht nofun).2 h.2.1, h.2.2.1, A.proved _ h.2.2.2.1, h.2.2.2.2⟩
  | used => simpa only [StageOk, F.view] using h
theorem slotOk (A : Follows p p') (ht : p.tag ≠ none) (ne : (p.set \ U.1).Nonempty) {b n ω} {z : (Γ.test U Z).Slot}
    (h : SlotOk j k t s id p b n ω z) :
    SlotOk j k t' s' id p' b n ω z where
  team := by rw [A.set, A.order]; exact h.team
  tossed := by rw [A.order, (A.tag ht).2]; exact h.tossed
  opened := F.view ▸ h.opened
  drawn := h.drawn
  scored i := by
    rw [A.order, F.sent]
    exact ⟨(h.scored i).1, (h.scored i).2.1, fun e => let ⟨h1, h2⟩ := (h.scored i).2.2 e; ⟨h1, by rwa [A.shares _ h2]⟩⟩
  bit := A.order ▸ h.bit
  shown := by
    rw [A.set, A.order, F.sent]
    refine ⟨h.shown.1, fun v hv E hE => h.shown.2 v hv E ?_⟩
    obtain ⟨i, hi⟩ := ne
    rwa [A.shares _ ((h.scored i).2.2 (h.shown.1.1 (by simp [show z.shown = some v from hv]) i hi)).2] at hE
  closed := F.closed ▸ h.closed
  lead := A.set ▸ h.lead
  released e i hi := F.used _ _ _ (h.released e i (A.set ▸ hi))
end Frame

/-- A pool along a frame. What is new in it is shown apart. -/
theorem Sane.poolOk (H : Sane U Z j g N k t s c) (hT : ∀ t, Γ.ρ.T - 1 < (Γ.row t).T') (F : Frame t s c t' s' c') (hp : p ∈ s.pools id) (A : Follows p p')
    (joined : p'.joined ⊆ p.set)
    (entries : (∀ l, p'.entries l ≠ none → l ∈ p'.joined) ∧ (p'.tag ≠ none → ∀ l ∈ p'.set, p'.entries l ≠ none))
    (hidden : ∀ i ∉ U.1, (i ∈ p'.joined ↔ p'.entries i ≠ none) ∧ (i ∈ p'.joined ↔ (t'.2 i).pools id ≠ none))
    (base : (s'.base id ≠ none ↔ ∃ i ∈ p'.joined, i ∉ U.1) ∧ ∀ β ∈ s'.base id, β + p'.order.size ≤ s'.next)
    (twists : ∀ n, p.twists n = none → p'.twists n ≠ none → p'.tag ≠ none ∧ n < p.order.size)
    (shares : ∀ n, p.shares n = none → p'.shares n ≠ none → n < p.order.size)
    (slots : ∀ b n ω, n < p.order.K → p.twists (p.order.number b n) = none → p'.twists (p.order.number b n) = some ω →
      ∃ z ∈ slotAt s' c' id (p.order.number b n), SlotOk j k t' s' id p' b n ω z)
    (provedHidden : ∀ n l ct ch o, l ∉ U.1 → p.proved (n, l, ct, ch, o) = none → p'.proved (n, l, ct, ch, o) ≠ none →
      l ∈ p.set ∧ ∃ b m v, (n = p.order.number b m ∧ m < p.order.K) ∧ Bound g k s id p b l v ct ∧ Sent s c id n l ch o)
    (provedCorrupt : ∀ n l ct ch o r, l ∈ U.1 → p'.proved (n, l, ct, ch, o) = some r → p.proved (n, l, ct, ch, o) = some r ∨
      ∃ ω ∈ p'.twists n, ∃ E ∈ p'.shares n, ∃ e ∈ (p'.entries l).bind (· n), e.Proves (Γ.row p'.order.row) (ω l) ch r (o - E l))
    (listed : s.base id = none → s'.base id ≠ none → Γ.Δ.listed p.set p.order.row := by exact fun e e' => absurd e e') :
    PoolOk U Z j g k t' s' c' id p' := by
  have h := H.pools id p hp
  have tg {b i} (e : s.view (id, b, i) ≠ none) : p.tag ≠ none := (H.made_tag (H.view_made e) hp).1
  obtain ⟨J, E, T, tw, sh, pr, rfl⟩ := A.form
  refine ⟨⟨h.size.1, h.size.2.1, joined⟩, entries, hidden, base, fun n => ⟨fun e => ?_, fun e => ?_⟩,
    fun b n ω hn e => ?_, fun n l ct ch o hl e => ?_, fun n l ct ch o r hl e => ?_, fun b v hv e => ?_, fun b hb => ?_,
    fun e => (Classical.em (s.base id = none)).elim (listed · e) h.listed⟩
  · by_cases e' : p.twists n = none
    · exact twists n e' e
    · have := (h.range n).1 e'; exact ⟨(A.tag this.1).1 ▸ this.1, this.2⟩
  · by_cases e' : p.shares n = none
    · exact shares n e' e
    · exact (h.range n).2 e'
  · by_cases e' : p.twists (p.order.number b n) = none
    · exact slots b n ω hn e' e
    · have ht := ((h.range _).1 e').1
      obtain ⟨z, hz, ok⟩ := h.slots b n ω hn ((A.twists _ e').symm.trans e)
      exact ⟨z, F.slot (h.based hT ht) hz, F.slotOk A ht (hidden_in hT h.size.1) ok⟩
  · obtain ⟨h1, b, m, v, h2, h3, h4⟩ := (Classical.em (p.proved (n, l, ct, ch, o) = none)).elim (provedHidden n l ct ch o hl · e)
      (h.provedHidden n l ct ch o hl)
    have ht := tg (b := b) (i := l) (by simp [h3.1])
    exact ⟨h1, b, m, v, h2, F.bound A ht h3, F.wasSent (h.based hT ht) h4⟩
  · refine (provedCorrupt n l ct ch o r hl e).elim (fun e => ?_) fun h => h
    obtain ⟨ω, hω, E, hE, x, hx, pr'⟩ := h.provedCorrupt n l ct ch o r hl e
    have h1 : p.twists n ≠ none := by simp [show p.twists n = some ω from hω]
    exact ⟨ω, (A.twists n h1).trans hω, E, (A.shares n (by simp [show p.shares n = some E from hE])).trans hE, x,
      (A.tag ((h.range n).1 h1).1).2 ▸ hx, pr'⟩
  · rw [F.view] at hv; rw [F.closed]
    exact h.closes b v hv fun l hl => let ⟨sd, e⟩ := e l hl; F.seeds _ _ _ _ _ _ hv e
  · obtain ⟨v, seeds, h1, h2, h3⟩ := h.closed b (F.closed ▸ hb)
    rw [F.view, F.made]
    refine ⟨v, seeds, h1, fun l hl => F.table _ _ (h2 l hl), fun n hn => ?_⟩
    obtain ⟨pads, h4, z, hz, h5⟩ := h3 n hn
    exact ⟨pads, fun l hl => F.table _ _ (h4 l hl), z, F.slot (h.based hT (tg (h1 ▸ Option.some_ne_none v))) hz, h5⟩
/-- A pool that the move leaves alone. -/
theorem Sane.poolSame (H : Sane U Z j g N k t s c) (hT : ∀ t, Γ.ρ.T - 1 < (Γ.row t).T') (F : Frame t s c t' s' c') (hp : p ∈ s.pools id)
    (hl : ∀ i ∉ U.1, ((t'.2 i).pools id ≠ none ↔ (t.2 i).pools id ≠ none)) (hb : s'.base id = s.base id) :
    PoolOk U Z j g k t' s' c' id p :=
  have h := H.pools id p hp
  H.poolOk hT F hp (.refl p) h.size.2.2 h.entries (fun i hi => ⟨(h.hidden i hi).1, (h.hidden i hi).2.trans (hl i hi).symm⟩)
    (hb ▸ ⟨h.base.1, fun β e => (h.base.2 β e).trans F.next⟩) (fun _ e e' => absurd e e') (fun _ e e' => absurd e e')
    (fun _ _ _ _ e e' => by simp [e] at e') (fun _ _ _ _ _ _ e e' => absurd e e') (fun _ _ _ _ _ _ _ e => .inl e)
    fun e e' => absurd (hb.trans e) e'
/-- What a ledger holds of a pool. -/
def HeldOk (g : Bytes → Out) (k : Public) (s : Sim Γ) (c : Core U Z) (i : Party Γ.ρ) (id : B32) (h : Held Γ) : Prop :=
  i ∉ U.1 ∧ ∃ p ∈ s.pools id, h.set = p.set ∧ h.order = p.order ∧
    (h.tag ≠ none → h.tag = p.tag) ∧ ∀ b, StageOk g k s c id p b i (h.stage b) ∧ (h.stage b ≠ .fresh → h.tag ≠ none ∧ b < p.order.blocks)
/-- An entry of a ledger that the move leaves alone, if its party proves nothing new. -/
theorem Sane.heldSame (H : Sane U Z j g N k t s c) (hT : ∀ t, Γ.ρ.T - 1 < (Γ.row t).T') (F : Frame t s c t' s' c') {i h} (hh : h ∈ (t.2 i).pools id)
    (hp : ∀ p ∈ s.pools id, ∀ p' ∈ s'.pools id, ∀ n ct ch x, p.proved (n, i, ct, ch, x) = none → p'.proved (n, i, ct, ch, x) = none) :
    HeldOk g k s' c' i id h := by
  obtain ⟨hi, p, hq, h1, h2, h3, h4⟩ := H.ledgers i id h hh
  obtain ⟨p', hq', A⟩ := F.pools id p hq
  refine ⟨hi, p', hq', A.set ▸ h1, A.order ▸ h2, fun e => by rw [(A.tag (h3 e ▸ e)).1, h3 e], fun b => ⟨?_, A.order ▸ (h4 b).2⟩⟩
  refine F.stage A (fun e => ?_) (fun _ _ _ _ _ => hp p hq p' hq' _ _ _ _) (h4 b).1
  have e' := ((h4 b).2 e).1
  exact ⟨h3 e' ▸ e', (H.pools id p hq).based hT (h3 e' ▸ e')⟩
theorem Sane.basesSame (H : Sane U Z j g N k t s c) (F : Frame t s c t' s' c') (hb : s'.base = s.base) :
    (∀ id, s'.base id ≠ none → s'.pools id ≠ none) ∧ ∀ id id', id ≠ id' → ∀ β ∈ s'.base id, ∀ β' ∈ s'.base id',
      ∀ p ∈ s'.pools id, ∀ p' ∈ s'.pools id', β + p.order.size ≤ β' ∨ β' + p'.order.size ≤ β := by
  have old {id} (e : s.base id ≠ none) : ∃ q ∈ s.pools id, ∃ q' ∈ s'.pools id, Follows q q' :=
    let ⟨q, hq⟩ := Option.ne_none_iff_exists'.1 (H.bases.1 id e); ⟨q, hq, F.pools id q hq⟩
  rw [hb]
  refine ⟨fun id e => let ⟨_, _, q', hq', _⟩ := old e; by simp [show s'.pools id = some q' from hq'],
    fun id id' ne β hβ β' hβ' p hp p' hp' => ?_⟩
  obtain ⟨q, hq, _, h1, A⟩ := old (id := id) (by simp [show s.base id = some β from hβ])
  obtain ⟨q', hq', _, h2, A'⟩ := old (id := id') (by simp [show s.base id' = some β' from hβ'])
  obtain rfl := Option.mem_unique h1 hp
  obtain rfl := Option.mem_unique h2 hp'
  rw [A.order, A'.order]; exact H.bases.2 id id' ne β hβ β' hβ' q hq q' hq'
theorem Sane.nextSame (H : Sane U Z j g N k t s c) (F : Frame t s c t' s' c') (hn : s'.next = s.next) :
    ∃ G ⊆ joins t'.1, s'.next = ∑ x ∈ G, x.2.size ∧ ∀ x ∈ G, s'.base x.1 ≠ none :=
  let ⟨G, h1, h2, h3⟩ := H.next.1
  ⟨G, h1.trans (joins_mono F.events), hn.trans h2, fun x hx => by rw [F.base _ (h3 x hx)]; exact h3 x hx⟩
/-- The invariant along a frame. -/
theorem Sane.frame (H : Sane U Z j g N k t s c) (F : Frame t s c t' s' c')
    (pools : ∀ id, ∀ p ∈ s'.pools id, PoolOk U Z j g k t' s' c' id p)
    (ledgers : ∀ i id, ∀ h ∈ (t'.2 i).pools id, HeldOk g k s' c' i id h)
    (approved : ∀ i run M, (t'.2 i).approved run = some M → Approved k t'.1 M)
    (bases : (∀ id, s'.base id ≠ none → s'.pools id ≠ none) ∧ ∀ id id', id ≠ id' → ∀ β ∈ s'.base id, ∀ β' ∈ s'.base id',
      ∀ p ∈ s'.pools id, ∀ p' ∈ s'.pools id', β + p.order.size ≤ β' ∨ β' + p'.order.size ≤ β)
    (next : (∃ F ⊆ joins t'.1, s'.next = ∑ x ∈ F, x.2.size ∧ ∀ x ∈ F, s'.base x.1 ≠ none) ∧ ∑ x ∈ joins t'.1, x.2.size ≤ N.a)
    (places : ∀ a, c.1.1 a = none → c'.1.1 a ≠ none →
      a < N.a ∧ ∃ id n, ∃ p ∈ s'.pools id, s'.base id ≠ none ∧ p.twists n ≠ none ∧ a = s'.place id n)
    (contents : ∀ id tag b mu cms sums id' tag' b' mu' cms' sums' v, s'.table (.content id tag b mu cms sums) = some v →
      s'.table (.content id' tag' b' mu' cms' sums') = some v →
      (Ora.content id tag b mu cms sums : Ora Γ) = .content id' tag' b' mu' cms' sums')
    (commits : ∀ id i b sd v, s'.table (.padCommit id i b sd) = some v →
      (∀ sd', s'.table (.padCommit id i b sd') = some v → sd' = sd) ∧ (s'.view (id, b, i) = none → ∀ x ∈ s'.made (id, b, i), x.1 ≠ v)) :
    Sane U Z j g N k t' s' c' where
  pub := F.pub ▸ H.pub
  pools := pools
  ledgers := ledgers
  approved := approved
  bases := bases
  next := next
  places a e := by
    by_cases e' : c.1.1 a = none
    · exact places a e' e
    obtain ⟨h1, id, n, p, hp, h2, h3, h4⟩ := H.places a e'
    obtain ⟨p', hp', A⟩ := F.pools id p hp
    exact ⟨h1, id, n, p', hp', by rwa [F.base id h2], by rwa [A.twists n h3], by simpa only [Sim.place, F.base id h2] using h4⟩
  count := let ⟨G, h1, h2, h3⟩ := H.count
    ⟨G, h1.trans (answers_mono F.events), F.count.1.trans h2, fun x hx =>
      let ⟨p, hp, h4⟩ := h3 x hx; let ⟨p', hp', A⟩ := F.pools _ p hp; ⟨p', hp', fun i hi => F.used _ _ _ (h4 i (A.set ▸ hi))⟩⟩
  msgs := by
    obtain ⟨h1, G, h2, h3⟩ := H.msgs
    rw [F.count.2]
    refine ⟨fun m hm => (h1 m hm).mono F.events, G, h2, fun a ha => ?_⟩
    obtain ⟨z, hz, h4⟩ := h3 a ha
    exact ⟨z, (F.slots a (by simp [show c.1.1 a = some z from hz])).trans hz, h4⟩
  made id b i e := by
    obtain ⟨h1, p, hp, h2⟩ := H.made id b i (F.made ▸ e)
    obtain ⟨p', hp', A⟩ := F.pools id p hp
    exact ⟨F.busy _ _ _ h1, p', hp', by rw [A.order]; exact fun n hn => by rw [A.twists _ (h2 n hn)]; exact h2 n hn⟩
  view id b i v hv := by
    obtain ⟨h1, x, sd, h2, h3⟩ := H.view id b i v (F.view ▸ hv)
    exact ⟨h1.mono F.events, x, sd, F.made ▸ h2, F.table _ _ h3⟩
  sent id n i e := by
    obtain ⟨p, hp, h⟩ := H.sent id n i (F.sent ▸ e)
    obtain ⟨p', hp', A⟩ := F.pools id p hp
    exact ⟨p', hp', by rw [A.order, F.view]; exact h⟩
  closedPool id b e := by
    obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.1 (H.closedPool id b (F.closed ▸ e))
    obtain ⟨p', hp', -⟩ := F.pools id p hp
    simp [show s'.pools id = some p' from hp']
  bare ct n l e := by
    obtain ⟨h1, id, b, m, ch, o, p, hp, h2, h3, h4⟩ := H.bare ct n l (F.bare ▸ e)
    obtain ⟨p', hp', A⟩ := F.pools id p hp
    exact ⟨h1, id, b, m, ch, o, p', hp', A.order ▸ h2, A.proved _ h3, F.used _ _ _ h4⟩
  contents := contents
  commits := commits

end Glaze.Game.Sess
