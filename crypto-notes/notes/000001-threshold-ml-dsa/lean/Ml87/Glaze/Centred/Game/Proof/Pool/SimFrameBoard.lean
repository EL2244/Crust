import Ml87.Glaze.Centred.Game.Proof.Pool.SimFrameLow
-- A copy of `Glaze.Centred.Game.Proof.Pool.SimFrameBoard` at the constants of ML-DSA-87.
/-! # Moves on the board and on the coins keep the relation -/
noncomputable section
namespace Glaze.Game.Hybrid
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical
open Finset hiding image
open scoped ENNReal
variable {Γ : Setting} {C : Finset (Party Γ.ρ)} {k : Public} {s : Left Γ} {t : Right Γ}

theorem shiftOf_members {id S n} {g g' : Stand Γ} (E) 
    (coins : ∀ f : Coin → (ℕ → Party Γ.ρ → Coin) → Score, (g'.ideal.coins id).elim 0 (fun p => p.shares.elim 0 (f (p.named n p.last))) =
      (g.ideal.coins id).elim 0 fun p => p.shares.elim 0 (f (p.named n p.last)))
    (held : g'.held = g.held) (leaf : ∀ l ∈ S, g'.leaf id l n = g.leaf id l n) :
    ∀ l ∈ S, shiftOf C id S n g' E l = shiftOf C id S n g E l := fun l hl => by
  have e : ∑ m ∈ S ∩ C, (g'.leaf id m n).elim (0 : Score) (·.2.1) = ∑ m ∈ S ∩ C, (g.leaf id m n).elim 0 (·.2.1) :=
    sum_congr rfl fun m hm => by rw [leaf m (mem_inter.1 hm).1]
  simp only [shiftOf, coins fun x u => x.1 + ∑ l ∈ S, (u n l).1, held, leaf l hl, e]
/-- Each root in a complete list is frozen. -/
theorem Seats.frozen (h : Seats C s) {id L c} (hL : s.up.lists id = some L) (hc : s.coin.coins id = some c) {l} (hl : l ∈ c.set) :
    s.up.board.bound (id, l, (L l).1) ≠ none := by
  obtain ⟨c', hc', all, -⟩ := (h.lists id).2 L hL
  obtain rfl : c = c' := Option.some.inj (hc.symm.trans hc')
  obtain ⟨p, hp, two, e⟩ := all _ (h.taken id c hc).2.2.1
  obtain ⟨-, -, -, c', hc', set, -⟩ := h.honest _ id p hp
  obtain rfl : c = c' := Option.some.inj (hc.symm.trans hc')
  have : p.lines l = L l := by simpa [onSet, hl] using congrFun e l
  exact this ▸ ((h.roots _ id p hp).2 two).2 l (set ▸ hl)
theorem Seats.leaf_fixed (h : Seats C s) {u : Up Γ} (lists : u.lists = s.up.lists)
    (grow : ∀ r, s.up.board.bound r ≠ none → u.board.bound r = s.up.board.bound r) {id c} (hc : s.coin.coins id = some c) {l}
    (hl : l ∈ c.set) (n) : u.leaf id l n = s.up.leaf id l n := by
  rcases hL : s.up.lists id with _ | L
  · simp [Up.leaf, lists, hL]
  · simp [Up.leaf, lists, hL, grow _ (h.frozen hL hc hl)]
/-- Roots get bound, and statements get proved under roots that no honest party holds. -/
theorem Rel.board (h : Rel C k s t) (b : Ideal Γ) (empty : b.coins = fun _ => none)
    (grow : ∀ r, s.up.board.bound r ≠ none → b.bound r = s.up.board.bound r)
    (rooted : ∀ r x, b.proved (r, x) ≠ none → b.bound r ≠ none)
    (sound : ∀ r x y, b.proved (r, x) = some y → r.2.1 ∈ C →
      ∃ c e, b.bound r = some (some (c, e)) ∧ ∀ z : FullClaim Γ, z.shown = x → ∃ v ∈ e z.n, v.Proves z y)
    (own : ∀ l id p x, s.up.seats l id = some p → 1 ≤ p.step → b.proved ((id, l, p.own.1), x) ≠ none →
      s.up.board.proved ((id, l, p.own.1), x) ≠ none) :
    Rel C k (s.1, s.hash, { s.up with board := b }, s.2.2.2)
      ((t.log, t.st, { t.stand with ideal := { b with coins := t.stand.ideal.coins } }), t.2) := by
  have S := h.seats
  have lf := fun id c hc l hl n => S.leaf_fixed (u := { s.up with board := b }) rfl grow (id := id) (c := c) hc (l := l) hl n
  have sh : ∀ id n x, t.Shift C id n x → Right.Shift C
      ((t.log, t.st, { t.stand with ideal := { b with coins := t.stand.ideal.coins } }), t.2) id n x := by
    rintro id n x ⟨q, hq, v, hv, e⟩
    obtain ⟨c, hc, set, -⟩ := h.pools.present id q hq
    refine ⟨q, hq, v, hv, fun l hl => (e l hl).trans (.symm ?_)⟩
    refine shiftOf_members _ (fun _ => by rfl) (by rfl) (fun m hm => ?_) l hl
    have := lf id c hc m (set ▸ hm) n
    simpa only [Stand.leaf, Up.leaf, h.tables.lists, h.tables.bound] using this
  refine ⟨h.log, { h.logs with }, { h.tables with bound := rfl, proved := rfl, empty }, { S with rooted, sound, roots := ?_, lists := ?_ },
    { h.parties with pools := h.parties.shift sh }, ⟨h.pools.absent, fun id q hq => ?_⟩, h.good⟩
  · intro i id p hp
    obtain ⟨a₁, a₂⟩ := S.roots i id p hp
    exact ⟨fun e => (grow _ (by simp [a₁ e])).trans (a₁ e), fun e => ⟨(a₂ e).1, fun l hl =>
      (grow _ ((a₂ e).2 l hl)).trans_ne ((a₂ e).2 l hl)⟩⟩
  · intro id
    refine ⟨(S.lists id).1, fun L hL => ?_⟩
    obtain ⟨c, hc, a₁, a₂, a₃, a₄⟩ := (S.lists id).2 L hL
    refine ⟨c, hc, a₁, a₂, a₃, fun n hn => (a₄ n hn).trans (congrArg (· - _) (sum_congr rfl fun l hl => ?_))⟩
    exact congrArg (·.elim 0 (·.2)) (lf id c hc l (mem_inter.1 hl).1 n).symm
  · obtain ⟨c, hc, a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈⟩ := h.pools.present id q hq
    refine ⟨c, hc, a₁, a₂, a₃, a₄, fun l => (a₅ l).trans ?_, a₆, a₇, fun l hl p hp one z hz =>
      (a₈ l hl p hp one z (own l id p _ hp one hz)).imp_right (·.imp_right (·.imp fun x e => ⟨sh _ _ _ e.1, e.2⟩))⟩
    split_ifs with c₁ c₂
    · exact congrArg some (funext fun n => congrArg _ (lf id c hc l c₂.1 n).symm)
    · rfl
    · rfl
/-- A pool of coins is made, or a cheater takes its shares. -/
theorem Rel.coins (h : Rel C k s t) (z : B32 → Option (Coins Γ))
    (keep : ∀ id, ∀ c ∈ s.coin.coins id, ∃ c' ∈ z id, c'.set = c.set ∧ c'.order = c.order ∧ (c'.named = c.named ∧ c'.last = c.last) ∧ c.taken ⊆ c'.taken ∧
      (c.shares ≠ none → c'.shares = c.shares))
    (taken : ∀ id, ∀ c ∈ z id, #c.set = (Γ.row c.order.row).T' ∧ c.order.size < 2 ^ 16 ∧ c.last ∈ c.set \ C ∧
      (∀ i ∈ c.taken, i ∉ C → s.up.seats i id ≠ none) ∧ ∀ u ∈ c.shares, ∀ n < c.order.size, ∀ l, l ≠ c.last → u n l = c.named n l) :
    Rel C k (s.1, s.hash, s.up, { s.coin with coins := z }, s.2.2.2.2)
      ((t.log, t.st, { t.stand with ideal := { t.stand.ideal with coins := z } }), t.2) := by
  have S := h.seats
  have shares (id) : ∀ a ∈ s.coin.coins id, a.shares ≠ none → (z id).bind (·.shares) = a.shares := fun a ha e => by
    obtain ⟨c', hc', -, -, -, -, b⟩ := keep id a ha
    rw [Option.mem_def.1 hc', Option.bind_some, b e]
  have co (i id p) (hp : s.up.seats i id = some p) := S.coin_fixed hp (c := { s.coin with coins := z }) (shares id) fun _ _ e => e
  have sh : ∀ id n x, t.Shift C id n x → Right.Shift C
      ((t.log, t.st, { t.stand with ideal := { t.stand.ideal with coins := z } }), t.2) id n x := by
    rintro id n x ⟨q, hq, v, hv, e⟩
    refine ⟨q, hq, v, hv, fun l hl => (e l hl).trans (.symm ?_)⟩
    refine shiftOf_members _ ?_ (by rfl) (fun _ _ => by rfl) l hl
    obtain ⟨i, hi⟩ := not_forall.1 fun e => by simpa [Option.mem_def.1 hq] using (h.pools.absent id).2 e
    obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.1 hi
    obtain ⟨-, -, -, c, hc, -, -, -, b, -⟩ := S.honest i id p hp
    obtain ⟨c', hc', -, -, ⟨e₁, e₂⟩, -, e₃⟩ := keep id c hc
    intro f
    show (z id).elim 0 _ = _
    rw [h.tables.coins, Option.mem_def.1 hc, Option.mem_def.1 hc', Option.elim_some, Option.elim_some, e₁, e₂, e₃ b]
  refine ⟨h.log, h.logs, { h.tables with coins := rfl }, { S with taken, honest := ?_, lam := ?_, lists := ?_, ready := ?_ },
    { h.parties with stand := ?_, held := ?_, pools := h.parties.shift sh }, ⟨h.pools.absent, fun id q hq => ?_⟩, h.good⟩
  · intro i id p hp
    obtain ⟨a₁, a₂, a₃, c, hc, b₁, b₂, b₃, b₄, b₅⟩ := S.honest i id p hp
    obtain ⟨c', hc', e₁, e₂, -, e₃, e₄⟩ := keep id c hc
    exact ⟨a₁, a₂, a₃, c', hc', e₁.trans b₁, e₂ ▸ b₂, e₃ b₃, (e₄ b₄).trans_ne b₄, b₅⟩
  · intro id i
    refine ⟨(S.lam id i).1, fun p hp b => ?_⟩
    obtain ⟨a₁, a₂, a₃⟩ := (S.lam id i).2 p hp b
    exact ⟨a₁, a₂, fun n => (a₃ n).trans (congrArg _ (congrFun (co i id p hp) n).symm)⟩
  · intro id
    refine ⟨(S.lists id).1, fun L hL => ?_⟩
    obtain ⟨c, hc, a⟩ := (S.lists id).2 L hL
    obtain ⟨c', hc', e₁, e₂, e₃, -⟩ := keep id c hc
    refine ⟨c', hc', ?_⟩
    rw [e₁, e₂, e₃.1, e₃.2]; exact a
  · intro i id p hp e
    refine ⟨(S.ready i id p hp e).1, fun c' hc' => ?_⟩
    obtain ⟨-, -, -, c, hc, -⟩ := S.honest i id p hp
    obtain ⟨c'', hc'', e₁, e₂, e₃, -⟩ := keep id c hc
    obtain rfl := Option.mem_unique hc' hc''
    rw [e₁, e₂, e₃.1, e₃.2]; exact (S.ready i id p hp e).2 c hc
  · intro i hi
    refine (h.parties.stand i hi).trans (congrArg _ (funext fun id => ?_))
    show (s.up.seats i id).map _ = (s.up.seats i id).map _
    rcases hp : s.up.seats i id with _ | p
    · rfl
    · simp only [Option.map_some, roundOf, co i id p hp]
  · intro i id p hp
    exact (h.parties.held i id p hp).trans (by simp only [co i id p hp])
  · obtain ⟨c, hc, a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈⟩ := h.pools.present id q hq
    obtain ⟨c', hc', e₁, e₂, -⟩ := keep id c hc
    refine ⟨c', hc', ?_⟩
    rw [e₁, e₂]
    exact ⟨a₁, a₂, a₃, a₄, a₅, a₆, a₇, fun l hl p hp one z hz =>
      (a₈ l hl p hp one z hz).imp_right (·.imp_right (·.imp fun x e => ⟨sh _ _ _ e.1, e.2⟩))⟩

end Glaze.Game.Hybrid
