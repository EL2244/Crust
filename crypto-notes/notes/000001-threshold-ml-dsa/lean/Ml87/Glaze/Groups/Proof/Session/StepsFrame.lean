import Ml87.Glaze.Groups.Proof.Session.StepsSane
-- A copy of `Ml87.Glaze.Joined.Proof.Session.StepsFrame` for keys on small groups.
/-! # Sessions: what a move leaves in place -/
noncomputable section
namespace Glaze.Game.Joined.Sess
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
variable {Γ : Setting} {B : Order Γ} {U : PieceSet Γ.ρ} {Z : ℝ} {j : Party Γ.ρ} {g : Bytes → Out} {N : Test.Counts} {k : Public}
  {t t' : Top Γ} {s s' : Sim Γ} {c c' : Core U Z} {id : Sid} {p p' : Pool Γ}

theorem hidden_in (hT : ∀ t, Γ.ρ.T - 1 < (Γ.line t).T') {S : Finset (Party Γ.ρ)} (h : #S = B.line.T') : (S \ U.1).Nonempty := by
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
  tossed : q.tossed ≠ none → q'.tossed = q.tossed ∧ q'.entries = q.entries ∧ q'.joined = q.joined
  spins : ∀ n, q.spins n ≠ none → q'.spins n = q.spins n
  shares : ∀ n, q.shares n ≠ none → q'.shares n = q.shares n
  links : q.links ≠ none → q'.links = q.links
  proved : ∀ x, q.proved x ≠ none → q'.proved x ≠ none
theorem Follows.refl (q : Pool Γ) : Follows q q := ⟨rfl, rfl, fun _ => ⟨rfl, rfl, rfl⟩, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ h => h⟩
/-- A later pool has the set and the order of the earlier one by its form. -/
theorem Follows.form (A : Follows p p') : ∃ J E T tw sh li pr, p' = { p with joined := J, entries := E, tossed := T, spins := tw, shares := sh, links := li, proved := pr } :=
  ⟨p'.joined, p'.entries, p'.tossed, p'.spins, p'.shares, p'.links, p'.proved, by rw [← A.set, ← A.order]⟩
theorem Follows.part (A : Follows p p') (ht : p.tossed ≠ none) {n} (h : p.shares n ≠ none) : p'.part n = p.part n := by
  funext l; simp only [Pool.part, (A.tossed ht).2.1, (A.tossed ht).2.2, A.shares n h]
theorem Follows.known (A : Follows p p') (ht : p.tossed ≠ none) {n} (h : p.shares n ≠ none) : knownPart U p' n = knownPart U p n := by
  simp only [knownPart, (A.tossed ht).1, (A.tossed ht).2.2, A.part ht h]
theorem Follows.cheating (A : Follows p p') (ht : p.tossed ≠ none) : p'.cheating U = p.cheating U := by
  funext b n l; simp only [Pool.cheating, (A.tossed ht).2.1, A.order]
theorem Follows.off (A : Follows p p') (ht : p.tossed ≠ none) : Off p' ↔ Off p := by
  simp only [Off, gap, (A.tossed ht).1, (A.tossed ht).2.1, (A.tossed ht).2.2, A.set, A.order]
/-- A move that makes, opens, scores and releases nothing. -/
structure Frame (t : Top Γ) (s : Sim Γ) (c : Core U Z) (t' : Top Γ) (s' : Sim Γ) (c' : Core U Z) : Prop where
  pub : t'.1.pub = t.1.pub
  events : ∀ e ∈ t.1.events, e ∈ t'.1.events
  used : ∀ id b i, stageOf t id b i = some .used → stageOf t' id b i = some .used
  busy : ∀ id b i, (∃ x ∈ stageOf t id b i, x ≠ .fresh) → ∃ x ∈ stageOf t' id b i, x ≠ .fresh
  table : Keeps s.table s'.table
  stable : Stable s.table s'.table
  made : s'.made = s.made
  view : s'.view = s.view
  closed : s'.closed = s.closed
  sent : s'.sent = s.sent
  bare : s'.bare = s.bare
  blocks : ∀ a, c.1.blocks a ≠ none → c'.1.blocks a = c.1.blocks a
  count : c'.1.releases = c.1.releases ∧ c'.2 = c.2
  pools : ∀ id, ∀ q ∈ s.pools id, ∃ q' ∈ s'.pools id, Follows q q'

/-! ## Facts on sane states -/
/-- A block that was made lies in a tossed pool, at a hidden member. -/
theorem Sane.made_tag (H : Sane U Z j g N k t s c) {b i} (h : s.made (id, b, i) ≠ none) (hp : p ∈ s.pools id) :
    p.tossed ≠ none ∧ i ∉ U.1 ∧ i ∈ p.joined ∧ b < p.order.blocks ∧ p.spins b ≠ none := by
  obtain ⟨⟨x, hx, ne⟩, q, hq, tw⟩ := H.made id b i h
  obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 hx
  obtain ⟨hi, -⟩ := H.ledgers i id y hy
  obtain rfl := Option.mem_unique hq hp
  have := (H.pools id _ hp).range.1 b tw
  exact ⟨this.1, hi, ((H.pools id _ hp).hidden i hi).2.1.2 (by simp [hy]), this.2, tw⟩
theorem Sane.view_made (H : Sane U Z j g N k t s c) {b i} (h : s.view (id, b, i) ≠ none) : s.made (id, b, i) ≠ none :=
  let ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 h; (H.view id b i v hv).2.1
/-- The digest of a view is held by its content. -/
theorem Sane.view_held (H : Sane U Z j g N k t s c) {b i v} (h : s.view (id, b, i) = some v) : HeldIn s.table v.2 :=
  let ⟨_, _, _, _, _, _, h⟩ := H.view id b i v h; ⟨_, _, h.2, rfl⟩
theorem Sane.sent_view (H : Sane U Z j g N k t s c) (hp : p ∈ s.pools id) {b i n} (hn : n < p.order.K)
    (h : s.sent (id, p.order.number b n) i ≠ none) : s.view (id, b, i) ≠ none := by
  obtain ⟨q, hq, b', n', e, h⟩ := H.sent id _ i h
  obtain rfl := Option.mem_unique hp hq
  rwa [(p.order.number_inj hn e.2 e.1).1]
theorem Sane.made_pool (H : Sane U Z j g N k t s c) {b i} (h : s.made (id, b, i) ≠ none) : s.pools id ≠ none := by
  obtain ⟨-, q, hq, -⟩ := H.made id b i h; simp [show s.pools id = some q from hq]

/-! ## The parts of the invariant along a frame -/
namespace Frame
variable (F : Frame t s c t' s' c')
include F
theorem block {b y} (h : y ∈ blockAt c id b) : y ∈ blockAt c' id b := (F.blocks _ (by rw [show c.1.blocks _ = some y from h]; nofun)).trans h
theorem slot {n z} (h : z ∈ slotAt c id B n) : z ∈ slotAt c' id B n :=
  let ⟨y, hy, e⟩ := Option.map_eq_some_iff.1 h; Option.map_eq_some_iff.2 ⟨y, F.block hy, e⟩
theorem commits : commits s' = commits s := by funext x; simp only [Sess.commits, F.made]
theorem bound (A : Follows p p') (ht : p.tossed ≠ none) {b i v ct} (h : Bound g k s id p b i v ct) : Bound g k s' id p' b i v ct :=
  ⟨F.view ▸ h.1, F.table _ _ (by rw [(A.tossed ht).1, A.set]; exact h.2)⟩
theorem wasSent {n i ch o} (h : Sent s c id B n i ch o) : Sent s' c' id B n i ch o :=
  let ⟨h, z, hz, e⟩ := h; ⟨F.sent ▸ h, z, F.slot hz, e⟩
theorem picked (A : Follows p p') {b n i v x} (h : Picked g k s id p b n i v x) : Picked g k s' id p' b n i v x := by
  obtain ⟨h0, cms, root, seeds, sum, pads, h1, h2, h3, h4, h5, h6⟩ := h
  rw [Picked, A.set, A.order, F.commits]
  exact ⟨h0, cms, root, seeds, sum, pads, h1.mono F.table, h2.mono F.table, h3.mono F.table, h4.mono F.table, h5, h6⟩
theorem viewed (A : Follows p p') (ht : p.tossed ≠ none) {b i v} (hm : s.made (id, b, i) ≠ none) (h : Viewed g k s id p b i v) : Viewed g k s' id p' b i v := by
  obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 hm
  have e : Sess.commits s (id, b, i) = some x.1 := by simp only [Sess.commits, hx, Option.map_some]
  exact ⟨F.bound A ht h.1, h.2.1, by rw [F.commits, e]; exact F.table _ _ (h.2.2.trans e)⟩
theorem stage (A : Follows p p') {b i st} (ht : st ≠ .fresh → p.tossed ≠ none) (hm : s.view (id, b, i) ≠ none → s.made (id, b, i) ≠ none)
    (hp : ∀ x : Claimed Γ, x.who = i → x.n / p.order.K = b → p.proved x = none → p'.proved x = none)
    (h : StageOk g k s c id p b i st) : StageOk g k s' c' id p' b i st := by
  obtain ⟨J, E, T, tw, sh, li, pr, rfl⟩ := A.form
  cases st with
  | fresh => exact (congrFun F.made _).trans h
  | committed => simpa only [StageOk, F.made, F.view] using h
  | bound v => exact ⟨F.viewed A (ht nofun) (hm (by rw [h.1.1.1]; nofun)) h.1, F.sent ▸ h.2⟩
  | scored v kept o =>
    refine ⟨F.viewed A (ht nofun) (hm (by rw [h.1.1.1]; nofun)) h.1, fun n hn => ?_, fun x h1 h2 => hp x h1 h2 (h.2.2 x h1 h2)⟩
    have := h.2.1 n hn
    cases e : kept n <;> rw [e] at this
    · exact F.sent ▸ this
    · exact ⟨F.wasSent this.1, this.2⟩
  | proved ct n x os l => exact ⟨h.1, A.proved _ h.2.1, h.2.2⟩
  | used => simpa only [StageOk, F.view] using h
theorem slotOk (A : Follows p p') (ht : p.tossed ≠ none) (ne : (p.set \ U.1).Nonempty) {b n ω} {z : (Γ.test U Z).Slot}
    (h : SlotOk k s id p b n ω z) : SlotOk k s' id p' b n ω z where
  opened := F.view ▸ h.opened
  drawn := h.drawn
  scored i := by
    rw [A.order, F.sent]
    exact ⟨(h.scored i).1, (h.scored i).2.1, fun e => let ⟨h1, h2⟩ := (h.scored i).2.2 e; ⟨h1, by rwa [A.shares _ h2]⟩⟩
  bit := A.order ▸ h.bit
  shown := by
    rw [A.set, A.order, F.sent]
    refine ⟨h.shown.1, fun v hv => ?_⟩
    obtain ⟨i, hi⟩ := ne
    rw [A.known ht ((h.scored i).2.2 (h.shown.1.1 (by simp [show z.shown = some v from hv]) i hi)).2]
    exact h.shown.2 v hv
  closed := F.closed ▸ h.closed
theorem blockOk (A : Follows p p') (ht : p.tossed ≠ none) (ne : (p.set \ U.1).Nonempty) {b ω y} (h : BlockOk (U := U) (Z := Z) j k t s id p b ω y) :
    BlockOk j k t' s' id p' b ω y where
  team := by rw [A.set, A.order]; exact h.team
  tossed := by rw [A.cheating ht]; exact h.tossed
  slots n hn := F.slotOk A ht ne (h.slots n (A.order ▸ hn))
  released e i hi := F.used _ _ _ (h.released e i (A.set ▸ hi))
end Frame

/-- What a proof of a party of `U` shows. -/
def Shows₀ (p : Pool Γ) (x : Claimed Γ) (r : ℤ) : Prop := ∃ τ ∈ p.tossed, ∃ ω ∈ p.spins (x.n / p.order.K), p.shares x.n ≠ none ∧
  ∃ u ∈ p.links, ∃ e ∈ (p.entries x.who).bind (· x.n), e.entry.Proves p.order.line ((ω x.who).at (x.n % p.order.K)) x.pick.2 r (x.o - p.part x.n x.who) ∧
    x.link = if x.who ∈ p.joined then u (x.n / 4) x.who else linkOf τ.lam e.E e.μ
/-- A pool along a frame. What is new in it is shown apart. -/
theorem Sane.poolOk (H : Sane U Z j g N k t s c) (hT : ∀ t, Γ.ρ.T - 1 < (Γ.line t).T') (F : Frame t s c t' s' c') (hp : p ∈ s.pools id) (A : Follows p p')
    (joined : p'.joined ⊆ p.set)
    (entries : (∀ l, p'.entries l ≠ none → l ∈ p'.set) ∧ (p'.tossed ≠ none → ∀ l ∈ p'.set, p'.entries l ≠ none))
    (hidden : ∀ i ∉ U.1, (i ∈ p'.joined ↔ p'.entries i ≠ none) ∧ (i ∈ p'.joined ↔ (t'.2 i).pools id ≠ none) ∧
      (i ∈ p'.joined → (id, p'.order) ∈ joins t'.1 ∧ Γ.Δ.listed p'.set p'.order.row))
    (even : p.tossed = none → ¬ Off p')
    (spins : ∀ b ω, p.spins b = none → p'.spins b = some ω → (p'.tossed ≠ none ∧ b < p.order.blocks) ∧ ∃ y ∈ blockAt c' id b, BlockOk j k t' s' id p' b ω y)
    (shares : ∀ n, p.shares n = none → p'.shares n ≠ none → p'.tossed ≠ none ∧ n < p.order.size)
    (provedHidden : ∀ x : Claimed Γ, x.who ∉ U.1 → p.proved x = none → p'.proved x ≠ none → x.who ∈ p.set ∧ ∃ b m v, (x.n = p.order.number b m ∧ m < p.order.K) ∧
      Bound g k s id p b x.who v x.ct ∧ Sent s c id p.order x.n x.who x.pick.2 x.o ∧ Picked g k s id p b m x.who v x.pick ∧ ∃ u ∈ p.links, x.link = u (x.n / 4) x.who)
    (provedCorrupt : ∀ (x : Claimed Γ) r, x.who ∈ U.1 → p'.proved x = some r → p.proved x = some r ∨ Shows₀ p' x r) :
    PoolOk U Z j g k t' s' c' id p' := by
  have h := H.pools id p hp
  have tg {b i} (e : s.view (id, b, i) ≠ none) : p.tossed ≠ none := (H.made_tag (H.view_made e) hp).1
  have part := @A.part; have off := A.off
  obtain ⟨J, E, T, tw, sh, li, pr, rfl⟩ := A.form
  refine ⟨⟨h.size.1, h.size.2.1, joined⟩, entries, hidden, ⟨fun n e => ?_, fun n e => ?_⟩, fun e => ?_,
    fun b ω e => ?_, fun x hl e => ?_, fun x r hl e => ?_, fun b v cms root seeds hv e1 e2 e3 => ?_, fun b hb => ?_⟩
  · by_cases e' : p.spins n = none
    · obtain ⟨ω, e⟩ := Option.ne_none_iff_exists'.1 e; exact (spins n ω e' e).1
    · have := h.range.1 n e'; exact ⟨(A.tossed this.1).1 ▸ this.1, this.2⟩
  · by_cases e' : p.shares n = none
    · exact shares n e' e
    · have := h.range.2 n e'; exact ⟨(A.tossed this.1).1 ▸ this.1, this.2⟩
  · by_cases e' : p.tossed = none
    · exact even e' e
    · exact h.even ((off e').1 e)
  · by_cases e' : p.spins b = none
    · exact (spins b ω e' e).2
    · obtain ⟨y, hy, ok⟩ := h.blocks b ω ((A.spins _ e').symm.trans e)
      exact ⟨y, F.block hy, F.blockOk A (h.range.1 b e').1 (hidden_in hT h.size.1) ok⟩
  · obtain ⟨h1, b, m, v, h2, h3, h4, h5, u, hu, h6⟩ := (Classical.em (p.proved x = none)).elim (provedHidden x hl · e) (h.provedHidden x hl)
    have ht := tg (b := b) (i := x.who) (by simp [h3.1])
    exact ⟨h1, b, m, v, h2, F.bound A ht h3, F.wasSent h4, F.picked A h5, u, (A.links (by rw [show p.links = some u from hu]; nofun)).trans hu, h6⟩
  · refine (provedCorrupt x r hl e).elim (fun e => ?_) fun h => h
    obtain ⟨τ, hτ, ω, hω, hE, u, hu, y, hy, pr', li'⟩ := h.provedCorrupt x r hl e
    have ht : p.tossed ≠ none := by rw [show p.tossed = some τ from hτ]; nofun
    exact ⟨τ, (A.tossed ht).1.trans hτ, ω, (A.spins _ (by rw [show p.spins _ = some ω from hω]; nofun)).trans hω, by rwa [A.shares _ hE],
      u, (A.links (by rw [show p.links = some u from hu]; nofun)).trans hu, y, (A.tossed ht).2.1 ▸ hy, by rwa [part ht hE], (A.tossed ht).2.2 ▸ li'⟩
  · rw [F.view] at hv; rw [F.commits] at e3; rw [F.closed]
    have e1 := e1.old F.stable (H.view_held hv)
    exact h.closes b v cms root seeds hv e1 (e2.old F.stable e1) e3
  · obtain ⟨v, cms, root, seeds, h1, h2, h3, h4⟩ := h.closed b (F.closed ▸ hb)
    rw [F.view, F.commits]
    refine ⟨v, cms, root, seeds, h1, h2.mono F.table, h3.mono F.table, fun n hn sum e => ?_⟩
    obtain ⟨pads, h5, z, hz, h6⟩ := h4 n hn sum (e.old F.stable h2.held_root)
    exact ⟨pads, h5.mono F.table, z, F.slot hz, h6⟩
/-- A pool that the move leaves alone. -/
theorem Sane.poolSame (H : Sane U Z j g N k t s c) (hT : ∀ t, Γ.ρ.T - 1 < (Γ.line t).T') (F : Frame t s c t' s' c') (hp : p ∈ s.pools id)
    (hl : ∀ i ∉ U.1, ((t'.2 i).pools id ≠ none ↔ (t.2 i).pools id ≠ none)) : PoolOk U Z j g k t' s' c' id p :=
  have h := H.pools id p hp
  H.poolOk hT F hp (.refl p) h.size.2.2 h.entries (fun i hi => ⟨(h.hidden i hi).1, (h.hidden i hi).2.1.trans (hl i hi).symm,
      fun e => ((h.hidden i hi).2.2 e).imp_left (joins_mono F.events ·)⟩) (fun _ => h.even) (fun _ _ e e' => by simp [e] at e')
    (fun _ e e' => absurd e e') (fun _ _ e e' => absurd e e') fun _ _ _ e => .inl e
/-- What a ledger holds of a pool. -/
def HeldOk (g : Bytes → Out) (k : Public) (s : Sim Γ) (c : Core U Z) (i : Party Γ.ρ) (id : Sid) (h : Held Γ) : Prop :=
  i ∉ U.1 ∧ ∃ p ∈ s.pools id, h.set = p.set ∧ h.order = p.order ∧
    (h.tag ≠ none → h.tag = p.tossed.map (·.tag)) ∧ ∀ b, StageOk g k s c id p b i (h.stage b) ∧ (h.stage b ≠ .fresh → h.tag ≠ none ∧ b < p.order.blocks)
theorem tossed_of_tag {h : Held Γ} (e : h.tag ≠ none → h.tag = p.tossed.map (·.tag)) (ht : h.tag ≠ none) : p.tossed ≠ none :=
  fun c => ht (by rw [e ht, c]; rfl)
/-- An entry of a ledger that the move leaves alone, if its party proves nothing new. -/
theorem Sane.heldSame (H : Sane U Z j g N k t s c) (F : Frame t s c t' s' c') {i h} (hh : h ∈ (t.2 i).pools id)
    (hp : ∀ p ∈ s.pools id, ∀ p' ∈ s'.pools id, ∀ x : Claimed Γ, x.who = i → p.proved x = none → p'.proved x = none) : HeldOk g k s' c' i id h := by
  obtain ⟨hi, p, hq, h1, h2, h3, h4⟩ := H.ledgers i id h hh
  obtain ⟨p', hq', A⟩ := F.pools id p hq
  refine ⟨hi, p', hq', A.set ▸ h1, A.order ▸ h2, fun e => by rw [(A.tossed (tossed_of_tag h3 e)).1, h3 e], fun b => ⟨?_, A.order ▸ (h4 b).2⟩⟩
  exact F.stage A (fun e => tossed_of_tag h3 ((h4 b).2 e).1) H.view_made (fun x e _ => hp p hq p' hq' x e) (h4 b).1
/-- The blocks of the core are those of the pools whose toss was read. -/
def Placed (s : Sim Γ) (c : Core U Z) : Prop := ∃ F : Finset (Sid × ℕ), c.1.attempts = ∑ x ∈ F, (s.pools x.1).elim 0 (·.order.K) ∧
  (∀ x, x ∈ F ↔ ∃ p ∈ s.pools x.1, p.spins x.2 ≠ none) ∧ ∀ a, c.1.blocks a ≠ none → ∃ x ∈ F, a = place x.1 x.2
/-- No toss was read anew. -/
theorem Sane.placedSame (H : Sane U Z j g N k t s c) (F : ∀ id, ∀ q ∈ s.pools id, ∃ q' ∈ s'.pools id, Follows q q')
    (old : ∀ id b, ∀ q' ∈ s'.pools id, q'.spins b ≠ none → ∃ q ∈ s.pools id, q.spins b ≠ none) (att : c'.1.attempts = c.1.attempts)
    (blocks : ∀ a, c'.1.blocks a ≠ none → c.1.blocks a ≠ none) : Placed s' c' := by
  obtain ⟨G, h1, h2, h3⟩ := H.places
  refine ⟨G, att.trans (h1.trans (sum_congr rfl fun x hx => ?_)), fun x => (h2 x).trans ⟨fun ⟨q, hq, e⟩ => ?_, fun ⟨q, hq, e⟩ => old _ _ q hq e⟩,
    fun a e => h3 a (blocks a e)⟩
  · obtain ⟨q, hq, -⟩ := (h2 x).1 hx
    obtain ⟨q', hq', A⟩ := F _ q hq
    rw [show s.pools x.1 = some q from hq, show s'.pools x.1 = some q' from hq', Option.elim_some, Option.elim_some, A.order]
  · obtain ⟨q', hq', A⟩ := F _ q hq
    exact ⟨q', hq', by rwa [A.spins _ e]⟩
/-- A commitment of a hidden party is that of one place, and it has no preimage until it opens. -/
def Unopened (s : Sim Γ) : Prop := ∀ x v, commits s x = some v → (∀ x', commits s x' = some v → x' = x) ∧
  ∀ z w, s.table z = some w → out z w = some v → s.view x ≠ none ∧ ∃ sd, z = .padCommit x.1 x.2.2 x.2.1 sd
/-- The invariant along a frame. -/
theorem Sane.frame (H : Sane U Z j g N k t s c) (F : Frame t s c t' s' c')
    (pools : ∀ id, ∀ p ∈ s'.pools id, PoolOk U Z j g k t' s' c' id p)
    (ledgers : ∀ i id, ∀ h ∈ (t'.2 i).pools id, HeldOk g k s' c' i id h)
    (approved : ∀ i run M, (t'.2 i).approved run = some M → Approved k t'.1 M)
    (cap : ∑ x ∈ joins t'.1, x.2.size ≤ N.a) (places : Placed s' c') (unique : OneWay s'.table) (fresh : Unopened s') : Sane U Z j g N k t' s' c' where
  pub := F.pub ▸ H.pub
  pools := pools
  ledgers := ledgers
  approved := approved
  cap := cap
  places := places
  count := let ⟨G, h1, h2, h3⟩ := H.count
    ⟨G, h1.trans (answers_mono F.events), F.count.1.trans h2, fun x hx =>
      let ⟨p, hp, h4⟩ := h3 x hx; let ⟨p', hp', A⟩ := F.pools _ p hp; ⟨p', hp', fun i hi => F.used _ _ _ (h4 i (A.set ▸ hi))⟩⟩
  msgs := by
    obtain ⟨h1, G, h2, h3⟩ := H.msgs
    rw [F.count.2]
    refine ⟨fun m hm => (h1 m hm).mono F.events, G, h2, fun a ha => ?_⟩
    obtain ⟨z, hz, h4⟩ := h3 a ha
    exact ⟨z, (F.blocks a.1 (by simp [show c.1.blocks a.1 = some z from hz])).trans hz, h4⟩
  made id b i e := by
    obtain ⟨h1, p, hp, h2⟩ := H.made id b i (F.made ▸ e)
    obtain ⟨p', hp', A⟩ := F.pools id p hp
    exact ⟨F.busy _ _ _ h1, p', hp', by rwa [A.spins _ h2]⟩
  view id b i v hv := by
    obtain ⟨h1, h2, ⟨sd, h3⟩, p, hp, ct, h4⟩ := H.view id b i v (F.view ▸ hv)
    obtain ⟨p', hp', A⟩ := F.pools id p hp
    obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 h2
    have e : commits s (id, b, i) = some x.1 := by simp only [commits, hx, Option.map_some]
    exact ⟨h1.mono F.events, F.made ▸ h2, ⟨sd, by rw [F.commits, e]; exact F.table _ _ (h3.trans e)⟩, p', hp', ct, F.bound A (H.made_tag h2 hp).1 h4⟩
  sent id n i e := by
    obtain ⟨p, hp, h⟩ := H.sent id n i (F.sent ▸ e)
    obtain ⟨p', hp', A⟩ := F.pools id p hp
    exact ⟨p', hp', by rw [A.order, F.view]; exact h⟩
  closedPool id b e := by
    obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.1 (H.closedPool id b (F.closed ▸ e))
    obtain ⟨p', hp', -⟩ := F.pools id p hp
    simp [show s'.pools id = some p' from hp']
  bare lab l e := by
    obtain ⟨h1, id, b, m, ct, x, os, ls, p, hp, h2, h3, h4, h5⟩ := H.bare lab l (F.bare ▸ e)
    obtain ⟨p', hp', A⟩ := F.pools id p hp
    refine ⟨h1, id, b, m, ct, x, os, ls, p', hp', ?_⟩
    rw [A.order, A.set]
    exact ⟨h2, F.table _ _ h3, fun l' hl => A.proved _ (h4 l' hl), F.used _ _ _ h5⟩
  unique := unique
  fresh := fresh

end Glaze.Game.Joined.Sess
