import Ml87.Glaze.Groups.Proof.Pool.SimCommitTools
-- A copy of `Ml87.Glaze.Joined.Proof.Pool.SimClaims` for keys on small groups.
/-! # Links, statements and proofs: what each host answers once rotations, ties and shares are drawn -/
noncomputable section
namespace Glaze.Game.Joined.Hybrid
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest Matrix
open Finset hiding image
open scoped ENNReal
variable {Γ : Setting} {ν : PMF (Option Trial)} {C : Finset (Party Γ.ρ)} {Qa Qs : ℕ} {k : Public} {i : Party Γ.ρ} {id : Sid} {x : Claimed Γ}
  {ω : Party Γ.ρ → Spin Γ.R} {Υ : Tie} {q : Pool Γ} {τ : Tossed}

/-! ## The last hybrid -/
theorem lower_tie {seed l} {u : LowSt Γ} (h : u.2.2.2.table (.tie seed l) = some Υ) : lawWith (lowL C) (oracle (.tie seed l)) u = .pure (Υ, u) := by
  refine (lowL_toss C _ u).trans ?_
  simp only [tossHost, TossSt.read, ro_some _ h, PMF.pure_map, h, reduceCtorEq, false_and, or_false]
theorem lower_claim {p : Round Γ} {u : LowSt Γ} (tag : u.2.2.2.tossed p.seed = some id) (order : u.2.2.2.order id = p.order) (hn : x.n < p.order.size)
    (hω : u.2.2.2.spins (id, x.n / p.order.K) = some ω) (ht : u.2.2.2.table (.tie p.seed x.who) = some Υ) :
    lawWith (lowL C) (p.claim oracle x) u = .pure (claimOf p x ω Υ, u) := by
  have e : update u.2.2.2.spins (id, x.n / p.order.K) (some ω) = u.2.2.2.spins := by rw [← hω, update_eq_self]
  have e₁ := lower_turn C x.who tag (b := x.n / p.order.K) (by rw [order]; exact block_lt _ hn)
  have e₂ := lower_shifts C x.who tag (n := x.n) (order ▸ hn)
  simp only [order, hω, peek, Option.elim_some, PMF.pure_map, e] at e₁ e₂
  rw [Round.claim, lawWith_seq, e₁, PMF.pure_bind, lawWith_seq, e₂, PMF.pure_bind, lawWith_seq, lower_tie ht, PMF.pure_bind]; rfl
variable {p : Seat Γ} {β : Below Γ} (hi : i ∉ C) (hp : β.2.1.seats i id = some p) (five : p.step = 5)
include hi hp five
theorem callL_link (sent g) : callL ν C Qa i sent (.inr (.link id g)) β = .pure (p.links[g]?.map (·, fun _ => p.mine g), β) := by
  simp only [callL, top_ask C Qa hi, asking, Ask.pool, hp, five, if_true, lawWith_pure, PMF.pure_map]
variable (tag : β.2.2.2.2.2.tossed p.seed = some id) (order : β.2.2.2.2.2.order id = p.order) (hn : x.n < p.order.size)
  (hω : β.2.2.2.2.2.spins (id, x.n / p.order.K) = some ω) (ht : β.2.2.2.2.2.table (.tie p.seed x.who) = some Υ)
include tag order hn hω ht
theorem callL_check (sent) : callL ν C Qa i sent (.inr (.check id x)) β =
    .pure (!sent x.who && β.2.1.board.proved (p.toRound.node id x.who x.n, (claimOf p.toRound x ω Υ).shown) ≠ none, β) := by
  simp only [callL, top_ask C Qa hi, asking, Ask.pool, hp, five, true_and]
  cases sent x.who
  · rw [if_pos Bool.false_ne_true, lawWith_map, lower_claim tag order hn hω ht, PMF.pure_map, PMF.pure_map]; rfl
  · rw [if_neg (not_not.2 rfl), lawWith_pure, PMF.pure_map]; rfl
/-- The seat with the trial `t`, and the board with the proof if a trial was kept. -/
def Below.tried (β : Below Γ) (i : Party Γ.ρ) (id : Sid) (p : Seat Γ) (z : Node Γ × Shown) (t : Option Trial) : Below Γ :=
  let u := β.2.1.sit i id { p with trial := t.getD 0 }
  (β.1, if t = none then u else { u with board.proved := update u.board.proved z (some 0) }, β.2.2)
theorem callL_prove {c w a} (hc : β.2.2.1.coins id = some c) (hw : c.shares = some w) (mem : i ∈ c.set \ C) (hn' : x.n < c.order.size)
    (ha : β.2.2.1.real (id, x.n) = some a) (own : ∃ y, β.2.1.board.bound (p.toRound.node id i x.n) = some (some (some i, y))) (link : x.link = p.mine (x.n / 4))
    (sent r) : callL ν C Qa i sent (.inr (.prove id x r)) β =
      (if ∃ e ∈ p.entries x.n, e.Proves p.order.line ((ω x.who).at (x.n % p.order.K)) x.pick.2 r (x.o - (a i + (p.known (x.n / 4)).1 (Fin.ofNat _ x.n))) then ν
        else .pure none).map fun t => (t.isSome, β.tried i id p (p.toRound.node id i x.n, (claimOf p.toRound x ω Υ).shown) t) := by
  have e : update β.2.2.1.real (id, x.n) (some a) = β.2.2.1.real := by rw [← ha, update_eq_self]
  simp only [callL, top_ask C Qa hi, asking, Ask.pool, hp, if_pos five, lawWith_seq, lower_claim tag order hn hω ht, PMF.pure_bind, lower_share hc hw mem hn', ha,
    peek, Option.elim_some, PMF.pure_map, e, own, eq_true link, true_and]
  split_ifs
  · simp only [lawWith_seq, lawWith_sample, PMF.bind_map, PMF.map_bind, Function.comp_def, lawWith_pure, PMF.pure_map]; rfl
  · simp only [pure_bind, lawWith_pure, PMF.pure_map, Below.tried, if_true]
omit hi hp five tag order hn hω ht

/-! ## The check -/
section
variable {z : Sid → Option (Pool Γ)} (hq : z id = some q)
include hq
theorem callG_link (tossed : q.tossed = some τ) {w g} (links : q.links = some w) (hg : g < q.order.quartets) (T) :
    callG i (.inr (.link id g)) (z, T) = .pure (some (q.link τ g (w g), w g), z, T) := by
  simp only [callG_ask, check, poolFor, Ask.pool, hq, Option.elim_some, Pool.serve, tossed, links, Option.bind_eq_bind, Option.bind_some, hg, if_true, map_pure,
    lawWith_pure, PMF.pure_map]
  rw [← hq, update_eq_self]
theorem callG_check (T) : callG i (.inr (.check id x)) (z, T) = .pure (decide (q.proved x ≠ none), z, T) := by
  simp only [callG_ask, check, poolFor, Ask.pool, hq, Option.elim_some, Pool.serve, map_pure, lawWith_pure, PMF.pure_map]
  rw [← hq, update_eq_self]
theorem check_prove (tossed : q.tossed = some τ) (mem : x.who ∈ q.set) (hn : x.n < q.order.size) (hω : q.spins (x.n / q.order.K) = some ω) {E}
    (hE : q.shares x.n = some E) {r} {ok : Prop} (e : (∃ u ∈ q.links, ∃ e ∈ (q.entries x.who).bind (· x.n),
      e.entry.Proves q.order.line ((ω x.who).at (x.n % q.order.K)) x.pick.2 r (x.o - if x.who ∈ q.joined then E x.who else e.E (Fin.ofNat _ x.n)) ∧
      x.link = if x.who ∈ q.joined then u (x.n / 4) x.who else linkOf τ.lam e.E e.μ) ↔ ok) (T) :
    lawWith (envHost Γ) (check (some x.who) (.prove id x r) z) T =
      .pure ((decide ok, update z id (some { q with proved := if ok then update q.proved x (some r) else q.proved })), T) := by
  simp only [check, poolFor, Ask.pool, hq, Option.elim_some, Pool.serve, tossed, mem, hn, and_self, if_true, cell, hω, hE, pure_bind, map_pure, lawWith_pure, e]
end

/-! ## The simulator -/
variable {z : Stand Γ} {g : Game₁ Γ} {p : Round Γ} {c : Late Γ}
theorem law_spin {seed} (f : ℕ → ℕ) (tag : z.tossed seed = some id) (hc : z.ideal.1 id = some c) (hq : g.1.shared id = some q) (tossed : q.tossed ≠ none)
    (hb : f c.order.K < q.order.blocks) (hω : q.spins (f c.order.K) = some ω) :
    lawWith (checkHost Qa Qs) (z.spin seed f) g = .pure (some (c.order.K, ω), g) := by
  simp only [Stand.spin, tag, hc, Option.bind_some, Option.map_some, Option.elim_some, lawWith_map, move, lawWith_call]
  rw [check_ideal _ _ (by simp), check_spin _ hq tossed hb, hω]
  simp only [peek, Option.elim_some, PMF.pure_map, Option.join_some, Option.map_some]
  rw [← hω, update_eq_self, ← hq, update_eq_self]
/-- All that a statement reads is drawn. -/
structure Sees (z : Stand Γ) (g : Game₁ Γ) (id : Sid) (p : Round Γ) (x : Claimed Γ) (q : Pool Γ) (ω : Party Γ.ρ → Spin Γ.R) (Υ : Tie) : Prop where
  tag : z.tossed p.seed = some id
  coins : ∃ c ∈ z.ideal.1 id, c.order = p.order.bare
  pool : g.1.shared id = some q
  order : q.order = p.order
  tossed : q.tossed ≠ none
  lt : x.n < p.order.size
  spins : q.spins (x.n / p.order.K) = some ω
  tie : z.table (.tie p.seed x.who) = some Υ
theorem Sees.claim (a : Sees z g id p x q ω Υ) {Q : Type} {R : Q → Type} {o : (y : Ora₂ Γ) → Prog Q R y.Ans} {srv caller}
    (e : ∀ y, (o y).serve srv z = below ν C caller (.inl (.inr (.inr y))) z) :
    lawWith (checkHost Qa Qs) ((p.claim o x).serve srv z) g = .pure ((claimOf p x ω Υ, z), g) := by
  obtain ⟨c, hc, order⟩ := a.coins
  have K : c.order.K = p.order.K := by rw [order]; rfl
  have hb : x.n / p.order.K < q.order.blocks := by rw [a.order]; exact block_lt _ a.lt
  have e₁ := law_spin (Qa := Qa) (Qs := Qs) (fun _ => x.n / p.order.K) a.tag hc a.pool a.tossed hb a.spins
  have e₂ := law_spin (Qa := Qa) (Qs := Qs) (x.n / ·) a.tag hc a.pool a.tossed (K ▸ hb) (K ▸ a.spins)
  have e₃ : update z.table (.tie p.seed x.who) (some Υ) = z.table := by rw [← a.tie, update_eq_self]
  simp only [Round.claim, serve_seq, lawWith_seq, e, below, e₁, e₂, PMF.pure_bind, Option.elim_some, lawWith_pure, serve_pure, K]
  erw [law_read]
  simp only [a.tie, peek, Option.elim_some, PMF.pure_map, PMF.pure_bind, e₃]; rfl
theorem Sees.claiming (a : Sees z g id p x q ω Υ) : lawWith (checkHost Qa Qs) (claiming ν C p x z) g = .pure ((claimOf p x ω Υ, z), g) :=
  a.claim fun _ => serve_call ..
theorem Sees.check (a : Sees z g id p x q ω Υ) {rs : Rounds Γ} (hp : rs id = some p) (run pair sent y) : opR ν C Qa Qs i run pair sent y (.check id x) ((rs, z), g) =
    .pure (!sent x.who && z.ideal.2.proved (p.node id x.who x.n, (claimOf p x ω Υ).shown) ≠ none, (rs, z), g) := by
  simp only [opR_eq, relay, adapt, Ask.pool, hp]
  cases sent x.who
  · rw [if_neg Bool.false_ne_true, serve_seq, lawWith_map, lawWith_seq, a.claim (o := ora₂) (srv := below ν C (some i)) (caller := some i) fun _ => serve_call .., PMF.pure_bind]
    simp only [serve_map, post₂, serve_call, below, lawWith_map]
    erw [law_call]
    simp only [ideal₂, board]
    erw [PMF.pure_map, PMF.pure_map, PMF.pure_map, PMF.pure_map, PMF.pure_map]; rfl
  · simp only [if_true, serve_pure, map_pure, lawWith_pure, PMF.pure_map]; rfl
theorem Live.sees {s : Left Γ ν} {t : Right Γ ν} {p c L u w} (a : Live C s t i id p c L u q τ w) (h : Rel C k s t) (hn : x.n < p.order.size)
    (hω : s.toss.spins (id, x.n / p.order.K) = some ω) (ht : s.toss.table (.tie p.seed x.who) = some Υ) :
    Sees t.stand t.2 id (roundOf C s i id p) x q ω Υ :=
  ⟨h.tables.tossed ▸ a.ready.tossed, ⟨c, by rw [h.tables.ideal]; exact a.ready.coins, a.ready.order⟩, a.pool, a.order, a.tossed.trans_ne nofun, hn,
    (a.pooled.spins _).trans hω, (congrFun h.tables.pool _).trans ht⟩

end Glaze.Game.Joined.Hybrid
