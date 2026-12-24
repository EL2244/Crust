import Ml87.Glaze.Joined.Proof.Pool.SimFrameLow
-- A copy of `Glaze.Joined.Proof.Pool.SimFrameBoard` at the constants of ML-DSA-87.
/-! # Moves on the board and on the session keep the relation -/
noncomputable section
namespace Glaze.Game.Joined.Hybrid
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest Matrix
open Finset hiding image
open scoped ENNReal
variable {Γ : Setting} {ν : PMF (Option Trial)} {C : Finset (Party Γ.ρ)} {k : Public} {s : Left Γ ν} {t : Right Γ ν}

/-- Each node and key block in a complete list is frozen. -/
theorem Seats.frozen (h : Seats C s) {id L c} (hL : s.up.lists id = some L) (hc : s.coin.coins id = some c) {l} (hl : l ∈ c.set) :
    s.up.board.keyed (id, l, (L l).key) ≠ none ∧ ∀ b < c.order.blocks, s.up.board.bound (id, l, b, (L l).nodes.getD b 0) ≠ none := by
  obtain ⟨c', hc', all, -⟩ := (h.lists id).2 L hL
  obtain rfl : c = c' := Option.some.inj (hc.symm.trans hc')
  obtain ⟨p, hp, two, e, -⟩ := all _ (h.last hc)
  obtain ⟨set, order, -⟩ := (h.sat _ id p hp).session hc
  have : p.lines l = L l := by simpa [onSet, hl] using congrFun e l
  obtain ⟨a₁, a₂, a₃⟩ := ((h.sat _ id p hp).listed two).2 l (set ▸ hl)
  rw [this] at a₁ a₂ a₃
  refine ⟨a₂, fun b hb => a₃ b _ ?_⟩
  have : b < (L l).nodes.length := by rw [a₁]; rw [order] at hb; exact hb
  simp [this]
/-- Nodes get bound, and statements get proved on nodes that no honest party holds. -/
theorem Rel.board (h : Rel C k s t) (b : Board Γ) (bound : Grows (V := fun _ => _) s.up.board.bound b.bound)
    (keyed : Grows (V := fun _ => _) s.up.board.keyed b.keyed) (tied : s.up.board.tied ⊆ b.tied) (sound : Sound C b)
    (own : ∀ l id, ∀ p ∈ s.up.seats l id, 1 ≤ p.step → ∀ n, ∀ d ∈ p.own.nodes[n]?, ∀ x, b.proved ((id, l, n, d), x) ≠ none →
      s.up.board.proved ((id, l, n, d), x) ≠ none) :
    Rel C k (s.1, s.hash, { s.up with board := b }, s.2.2.2) ((t.log, t.st, { t.stand with ideal := (t.stand.ideal.1, b) }), t.2) := by
  have S := h.seats
  refine ⟨h.log, { h.logs with }, { h.tables with ideal := by rw [h.tables.ideal] },
    { S with
      board := sound, secrets := { S.secrets with }, lists id := ⟨(S.lists id).1, fun L hL => ?_⟩
      sat i id p hp := (S.sat i id p hp).mono (bound := bound) (keyed := keyed) (tied := tied) },
    { h.parties with }, ⟨h.pools.absent, fun id q hq => (h.pools.present id q hq).imp fun c a => ⟨a.1, { a.2 with
      cheaters l hl := ⟨(a.2.cheaters l hl).1, fun e he L hL n hn => ((a.2.cheaters l hl).2 e he L hL n hn).trans ?_⟩
      proved l p hp one n d hd x e := a.2.proved l p hp one n d hd x (own l id p hp one n d hd x e) }⟩⟩, h.good⟩
  · obtain ⟨c, hc, a₁, a₂, a₃⟩ := (S.lists id).2 L hL
    refine ⟨c, hc, a₁, fun l n hn => (a₂ l n hn).trans ?_, a₃⟩
    split_ifs with hl
    · obtain ⟨f₁, f₂⟩ := S.frozen hL hc (mem_inter.1 hl).1
      simp only [gapAt, bound.eq (f₂ n hn), keyed.eq f₁]
    · rfl
  · have mem : l ∈ c.set := by_contra fun m => by simp [(a.2.cheaters l hl).1.2 (.inl m)] at he
    obtain ⟨f₁, f₂⟩ := S.frozen hL a.1 mem
    have lt : n / q.order.K < c.order.blocks := by rw [← a.2.order.1]; exact Nat.div_lt_of_lt_mul (by rwa [mul_comm])
    simp only [Stand.leaf, h.tables.ideal, bound.eq (f₂ _ lt), keyed.eq f₁]
/-- What the relation holds of the session `c` alone. -/
def Dealt (C : Finset (Party Γ.ρ)) (u : Up Γ) (id : Sid) (c : Late Γ) : Prop :=
  Makes (· ∈ C) c.set c.order c.last ∧ (∀ i ∉ C, u.seats i id = none → i ∉ c.taken ∧ i ∉ c.sealed ∧ c.vouched i = none) ∧
    ∀ u ∈ c.shares, ∃ v ∈ c.vouched c.last, ∃ due ∈ c.due, (∀ l ∈ c.set \ C, c.vouched l = some v) ∧
      ∀ g < c.order.quartets, ∑ l ∈ c.set \ C, linkOf v.lam (u l g).1 (u l g).2 = v.links.getD g 0 - linkOf v.lam (due g).1 (due g).2
/-- The sessions change, and what honest members did in them stays. The check and its log may change too. -/
theorem Rel.session (h : Rel C k s t) (z : Sid → Option (Late Γ)) (sh : Sid → Option (Pool Γ))
    (keep : ∀ id, ∀ c ∈ s.coin.coins id, ∃ c' ∈ z id, ∀ i ∉ C, Kept i c c') (taken : ∀ id, ∀ c ∈ z id, Dealt C s.up id c)
    (opened : ∀ id, ∀ c ∈ z id, ∀ i ∉ C, (c.opened i).map (·.2) = s.coin.lam (id, i))
    (pools : Pools C (s.1, s.hash, s.up, { s.coin with coins := z }, s.2.2.2.2)
      ((t.log, t.st, { t.stand with ideal := (z, t.stand.ideal.2) }), { t.cfg with shared := sh }, t.table)) :
    Rel C k (s.1, s.hash, s.up, { s.coin with coins := z }, s.2.2.2.2)
      ((t.log, t.st, { t.stand with ideal := (z, t.stand.ideal.2) }), { t.cfg with shared := sh }, t.table) := by
  have S := h.seats
  have K (id c) (hc : c ∈ s.coin.coins id) : ∃ c' ∈ z id, Kept c.last c c' := (keep id c hc).imp fun _ a => ⟨a.1, a.2 _ (mem_sdiff.1 (S.last hc)).2⟩
  refine ⟨h.log, h.logs, { h.tables with ideal := by rw [h.tables.ideal] },
    { S with
      taken, opened, lists id := ⟨(S.lists id).1, fun L hL => ?_⟩, drawn id n := ⟨fun e => ?_, (S.drawn id n).2⟩
      sat i id p hp := (S.sat i id p hp).mono (coins := fun c hc => (keep id c hc).imp fun _ a => ⟨a.1, a.2 i (S.sat i id p hp).honest.1⟩) },
    { h.parties with stand i hi := h.rounds hi rfl rfl rfl (.refl _) rfl rfl fun id c hc w hw => ?_ }, pools, h.good⟩
  · obtain ⟨c, hc, a⟩ := (S.lists id).2 L hL
    obtain ⟨c', hc', k⟩ := K id c hc
    exact ⟨c', hc', by rw [k.set, k.order]; exact a⟩
  · obtain ⟨c, hc, a₁, a₂⟩ := (S.drawn id n).1 e
    obtain ⟨c', hc', k⟩ := K id c hc
    obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.1 a₁
    exact ⟨c', hc', by simp [Option.mem_def.1 (k.shares w hw)], k.order ▸ a₂⟩
  · obtain ⟨c', hc', k⟩ := K id c hc
    show (z id).bind _ = _
    rw [Option.mem_def.1 hc']; exact k.shares w hw
/-- A pool of the check beside a session that keeps its set, order and shares, and its part `due` once the toss is set. -/
theorem Pooled.session {id q c c'} (P : Pooled C s t id q c) (z) (γ : Game₁ Γ) (set : c'.set = c.set) (order : c'.order = c.order) (shares : c'.shares = c.shares)
    (due : q.tossed ≠ none → c'.due = c.due) : Pooled C (s.1, s.hash, s.up, { s.coin with coins := z }, s.2.2.2.2)
      ((t.log, t.st, { t.stand with ideal := (z, t.stand.ideal.2) }), γ) id q c' := { P with
  set := P.set.trans set.symm, order := ⟨P.order.1.trans order.symm, P.order.2⟩, cheaters := by rw [set]; exact P.cheaters
  tossed := ⟨P.tossed.1, fun τ hτ => by rw [set, due (by simp [Option.mem_def.1 hτ])]; exact P.tossed.2 τ hτ⟩
  shares := by rw [set]; exact P.shares
  links := by rw [shares]; exact P.links }
/-- The sessions change, and no shares are dealt. -/
theorem Rel.coins (h : Rel C k s t) (z : Sid → Option (Late Γ))
    (keep : ∀ id, ∀ c ∈ s.coin.coins id, ∃ c' ∈ z id, c'.shares = c.shares ∧ (s.up.lists id ≠ none → c'.due = c.due) ∧ ∀ i ∉ C, Kept i c c')
    (taken : ∀ id, ∀ c ∈ z id, Dealt C s.up id c) (opened : ∀ id, ∀ c ∈ z id, ∀ i ∉ C, (c.opened i).map (·.2) = s.coin.lam (id, i)) :
    Rel C k (s.1, s.hash, s.up, { s.coin with coins := z }, s.2.2.2.2) ((t.log, t.st, { t.stand with ideal := (z, t.stand.ideal.2) }), t.2) :=
  h.session z t.cfg.shared (fun id c hc => (keep id c hc).imp fun _ a => ⟨a.1, a.2.2.2⟩) taken opened ⟨h.pools.absent, fun id q hq => by
    obtain ⟨c, hc, P⟩ := h.pools.present id q hq
    obtain ⟨c', hc', a₁, a₂, a₃⟩ := keep id c hc
    have k := a₃ _ (mem_sdiff.1 (h.seats.last hc)).2
    exact ⟨c', hc', P.session z _ k.set k.order a₁ fun e => a₂ fun n => e (by simpa [h.seats.no_tag n] using P.tossed.1)⟩⟩

end Glaze.Game.Joined.Hybrid
