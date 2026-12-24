import Ml87.Glaze.Groups.Proof.Pool.SimAnswerSums
import Ml87.Glaze.Groups.Proof.Pool.SimFrameSeat
import Ml87.Glaze.Groups.Proof.Pool.SimScoreHosts
-- A copy of `Ml87.Glaze.Joined.Proof.Pool.SimLive` for keys on small groups.
/-! # What both sides hold of a pool after the pass -/
noncomputable section
namespace Glaze.Game.Joined.Hybrid
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest Matrix
open Finset hiding image
open scoped ENNReal
variable {Γ : Setting} {ν : PMF (Option Trial)} {C : Finset (Party Γ.ρ)} {k : Public} {s : Left Γ ν} {t : Right Γ ν} {i : Party Γ.ρ} {id : Sid} {p : Seat Γ}

/-- The pool of a ready seat in the check. -/
structure Live (C : Finset (Party Γ.ρ)) (s : Left Γ ν) (t : Right Γ ν) (i : Party Γ.ρ) (id : Sid) (p : Seat Γ) (c : Late Γ) (L : Party Γ.ρ → Listed)
    (u : Party Γ.ρ → ℕ → Quartet) (q : Pool Γ) (τ : Tossed) (w : ℕ → Party Γ.ρ → Four) : Prop where
  seat : s.up.seats i id = some p
  five : p.step = 5
  mem : i ∈ p.set \ C
  ready : Ready C s id p c L
  shares : c.shares = some u
  pool : t.cfg.shared id = some q
  pooled : Pooled C s t id q c
  set : q.set = p.set
  order : q.order = p.order
  joined : q.joined = p.set \ C
  tossed : q.tossed = some τ
  lam : τ.lam = p.lam
  links : q.links = some w
  mine : ∀ g, w g i = p.mine g
  link : ∀ g < p.order.quartets, p.links[g]? = some (q.link τ g (w g))
  law : ∀ n, q.sharing τ n = (sharing C c n).map (· + moved C s.up id p.set n)
  round : (t.st i).2 id = some (roundOf C s i id p)
theorem Rel.live (h : Rel C k s t) (hp : s.up.seats i id = some p) (five : p.step = 5) : ∃ c L u q τ w, Live C s t i id p c L u q τ w := by
  have S := h.seats.sat i id p hp
  obtain ⟨c, L, u, r, hu, mine⟩ := h.seats.readyOf hp five
  obtain ⟨q, hq, P⟩ := h.pooled hp r.coins
  obtain ⟨τ, hτ, tag⟩ := Option.map_eq_some_iff.1 (P.tossed.1.trans r.tag)
  obtain ⟨col, due, due'⟩ := P.tossed.2 τ hτ
  obtain ⟨w, hw, links⟩ := P.links.2 u hu
  have lam : τ.lam = p.lam := Option.some.inj (col.symm.trans (tag ▸ (S.linked (by omega)).1))
  have joined : q.joined = p.set \ C := Finset.ext fun l => (P.joined l).trans ⟨fun e => by
    obtain ⟨p', hp'⟩ := Option.ne_none_iff_exists'.1 e
    exact mem_sdiff.2 ⟨by rw [← r.set, h.seats.set_eq hp' r.coins]; exact (h.seats.sat l id p' hp').honest.2.1, (h.seats.sat l id p' hp').honest.1⟩,
    fun e => let ⟨_, hp', _⟩ := r.seats l e; hp'.trans_ne nofun⟩
  refine ⟨c, L, u, q, τ, w, hp, five, mem_sdiff.2 ⟨S.honest.2.1, S.honest.1⟩, r, hu, hq, P, P.set.trans r.set, P.order.2 i p hp, joined, hτ, lam, hw,
    fun g => (links i p hp g).trans (mine g).symm, fun g hg => ?_, fun n => sharing_shift C P.order.1 (r.set ▸ joined) ?_, ?_⟩
  · obtain ⟨four, all, d, hd, sum⟩ := h.seats.passed hp r.coins hu
    have each (l) (hl : l ∈ p.set \ C) : w g l = linkOf p.lam (u l g).1 (u l g).2 + linkOf p.lam (s.up.known id l g +
        signed (p.set \ C) l fun m => (s.key.hidden (.pads 0 id (min l m) (max l m) g)).getD (0 : Quartet)).1 (s.up.known id l g +
        signed (p.set \ C) l fun m => (s.key.hidden (.pads 0 id (min l m) (max l m) g)).getD (0 : Quartet)).2 := by
      obtain ⟨p', hp', four', view⟩ := all l hl
      rw [links l p' hp' g, ((h.seats.sat l id p' hp').linked (by omega)).2.2.2 g, show p'.lam = p.lam from congrArg Transcript.lam view, padsAt,
        h.seats.same _ _ _ _ hp' _ hp, if_pos hg, ← h.seats.set_eq hp' r.coins, r.set, Up.known, Option.mem_def.1 hp', Option.elim_some]
    have four₁ (j : Fin 4) : (4 * g + j) / 4 = g := by omega
    have four₂ (j : Fin 4) : Fin.ofNat 4 (4 * g + j) = j := Fin.ext (by simp only [Fin.ofNat]; omega)
    rw [Pool.link, joined, sum_congr rfl each, sum_add_distrib, sum g hg, ← linkOf_sum, sum_add_distrib,
      sum_signed (p.set \ C) fun a b => (s.key.hidden (.pads 0 id a b g)).getD (0 : Quartet), add_zero, due, due', lam, Option.mem_def.1 hd, r.set]
    simp only [four₁, four₂, Option.getD_some, Pi.sub_apply, Finset.sum_apply]
    rw [linkOf_sub, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ((S.checked four).1 ▸ hg), Option.getD_some]
    congr 1; abel
  · rw [due, r.set, sum_congr rfl fun l hl => show moved C s.up id p.set n l = _ from if_pos hl]
    simp only [Pi.sub_apply, Prod.fst_sub, Finset.sum_apply, Prod.fst_sum]
  · rw [h.parties.stand i S.honest.1]; simp only [hp, Option.map_some]
/-- The seat of a pool with a tag in a ledger. -/
theorem Rel.live_of (h : Rel C k s t) {g} (hi : i ∉ C) (hg : (s.ledger i).pools id = some g) (tag : g.tag ≠ none) :
    ∃ p c L u q τ w, Live C s t i id p c L u q τ w ∧ g.set = p.set ∧ g.order = p.order ∧ ∀ n, p.entries n = ((s.vault i).listed (id, n)).map (·.1) := by
  obtain ⟨p, hp, -, a, b, c, d, -⟩ := h.seats.ledger i hi id g hg
  obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 tag
  obtain ⟨_, _, _, _, _, _, l⟩ := h.live hp (c x hx).1
  exact ⟨p, _, _, _, _, _, _, l, a, b, d⟩

/-- The statement `x` in the view of the round `p`, with the rotations `ω` of its block and the matrix `Υ` of its tie. -/
abbrev claimOf (p : Round Γ) (x : Claimed Γ) (ω : Party Γ.ρ → Spin Γ.R) (Υ : Tie) : FullClaim Γ :=
  ⟨x.n, x.ct, x.pick, (ω x.who).at (x.n % p.order.K), p.lam, Υ, p.ties x.who, x.o, x.link, p.order.row⟩
theorem block_lt (B : Order Γ) {n} (hn : n < B.size) : n / B.K < B.blocks := Nat.div_lt_of_lt_mul (Nat.mul_comm .. ▸ hn)
variable {c L u q τ w} (a : Live C s t i id p c L u q τ w)
include a
/-- The node of an honest member is one of its own. -/
theorem Live.node (h : Rel C k s t) {l n} (hl : l ∈ p.set \ C) (hn : n < p.order.size) : ∃ p' ∈ s.up.seats l id, 1 ≤ p'.step ∧
    ∃ d ∈ p'.own.nodes[n / p.order.K]?, p.toRound.node id l n = (id, l, n / p.order.K, d) := by
  obtain ⟨p', hp', own, order, -, two⟩ := a.ready.seats l hl
  have lt : n / p.order.K < p'.own.nodes.length := by rw [((h.seats.sat l id p' hp').own (by omega)).1, order]; exact block_lt _ hn
  exact ⟨p', hp', by omega, _, List.getElem?_eq_getElem lt, by rw [Round.node, ← own, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem lt]; rfl⟩
/-- A proof of an honest member on the board was taken by the check. -/
theorem Live.honest_proved (h : Rel C k s t) {x : Claimed Γ} (hl : x.who ∈ p.set \ C) (hn : x.n < p.order.size) {ω Υ}
    (e : s.up.board.proved (p.toRound.node id x.who x.n, (claimOf p.toRound x ω Υ).shown) ≠ none) : q.proved x ≠ none := by
  obtain ⟨p', hp', one, d, hd, node⟩ := a.node h hl hn
  exact a.pooled.proved _ p' hp' one _ d hd _ (node ▸ e)
/-- A proof of a cheater before `i` on the board passes in the check. -/
theorem Live.cheater_proves (h : Rel C k s t) {x : Claimed Γ} (hl : x.who ∈ before p.set i ∩ C) (hn : x.n < p.order.size) {ω Υ r}
    (ht : s.toss.table (.tie p.seed x.who) = some Υ) (e : s.up.board.proved (p.toRound.node id x.who x.n, (claimOf p.toRound x ω Υ).shown) = some r) :
    ∃ e ∈ (q.entries x.who).bind (· x.n), e.entry.Proves q.order.line ((ω x.who).at (x.n % q.order.K)) x.pick.2 r (x.o - e.E (Fin.ofNat _ x.n)) ∧
      x.link = linkOf τ.lam e.E e.μ := by
  obtain ⟨pre, hC⟩ := mem_inter.1 hl
  have hS : x.who ∈ p.set := (mem_filter.1 pre).1
  obtain ⟨_, y, hy, all⟩ := h.seats.board.blocks _ _ _ e hC
  obtain ⟨v, leaf, -, link, tie, pv⟩ := all _ rfl
  obtain ⟨Υ', ht', tied⟩ := ((h.seats.sat i id p a.seat).checked (by have := a.five; omega)).2 _ pre
  obtain rfl := Option.mem_unique ht ht'
  obtain ⟨_, z, hz, short, tie'⟩ := h.seats.board.keys _ _ tied hC
  obtain ⟨c', hc', -, off, tags⟩ := (h.seats.lists id).2 L a.ready.list
  obtain rfl := Option.mem_unique hc' a.ready.coins
  have lines := a.ready.lines _ hS
  simp only [Round.node, ← lines] at hy hz
  have fits : hat z.1 = y.hat := by_contra fun ne => (tags _ a.ready.tag).2.1 _ _ ht ⟨x.n / p.order.K, by rw [a.ready.sized]; exact block_lt _ hn,
    (y.hat - hat z.1, y.ν - z.2), by
      rw [off _ _ (by rw [a.ready.order]; exact block_lt p.order hn), if_pos (mem_inter.2 ⟨a.ready.set ▸ hS, hC⟩)]
      simp only [gapAt, hy, hz, Option.join_some, Option.bind_eq_bind, Option.bind_some]; rfl,
    sub_ne_zero.2 (Ne.symm ne), by rw [mulVec_sub]; linear_combination (exp := 1) tie' - tie⟩
  obtain ⟨none', some'⟩ := a.pooled.cheaters _ hC
  obtain ⟨f, hf⟩ := Option.ne_none_iff_exists'.1 fun e => (none'.1 e).elim (· (a.ready.set ▸ hS)) (by simp [a.ready.list])
  refine ⟨{ v with entry.κ := z.1 }, ?_, ?_, a.lam ▸ link⟩
  · rw [hf, Option.bind_some, some' f hf L a.ready.list _ (a.order ▸ hn), a.order]
    simp only [Stand.leaf, h.tables.ideal, hy, hz, Option.join_some, Option.bind_eq_bind, Option.bind_some, show y.leaf x.n = _ from leaf, fits, if_true]
    rfl
  · rw [a.order]; exact pv _ short fits

end Glaze.Game.Joined.Hybrid
