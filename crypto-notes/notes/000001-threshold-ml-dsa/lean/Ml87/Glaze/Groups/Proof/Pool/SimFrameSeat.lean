import Ml87.Glaze.Groups.Proof.Pool.SimTools
-- A copy of `Ml87.Glaze.Joined.Proof.Pool.SimFrameSeat` for keys on small groups.
/-! # What a change in one pool leaves as it is -/
noncomputable section
namespace Glaze.Game.Joined.Hybrid
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest Matrix
open Finset hiding image
open scoped ENNReal
variable {Γ : Setting} {ν : PMF (Option Trial)} {C : Finset (Party Γ.ρ)} {k : Public} {s s' : Left Γ ν} {t : Right Γ ν} {u : Up Γ}
  {i : Party Γ.ρ} {id id' : Sid}

theorem sit_self (u : Up Γ) (i id p) : (u.sit i id p).seats i id = some p := by simp [Up.sit]
theorem sit_pool (u : Up Γ) (i l p) (h : id' ≠ id) : (u.sit i id p).seats l id' = u.seats l id' := by
  by_cases e : l = i
  · subst e; simp [Up.sit, h]
  · simp [Up.sit, e]
theorem sit_party (u : Up Γ) {l} (id id' p) (h : l ≠ i) : (u.sit i id p).seats l id' = u.seats l id' := by simp [Up.sit, h]
theorem sit_cases {l p p'} (h : (u.sit i id p).seats l id' = some p') :
    (l = i ∧ id' = id ∧ p' = p) ∨ ((l = i → id' ≠ id) ∧ u.seats l id' = some p') := by
  by_cases e : l = i ∧ id' = id
  · obtain ⟨rfl, rfl⟩ := e; rw [sit_self] at h; exact .inl ⟨rfl, rfl, (Option.some.inj h).symm⟩
  · refine .inr ⟨fun a b => e ⟨a, b⟩, ?_⟩
    by_cases a : l = i
    · rwa [sit_pool _ _ _ _ fun b => e ⟨a, b⟩] at h
    · rwa [sit_party _ _ _ _ a] at h
theorem sit_other {l p} (h : l = i → id' ≠ id) : (u.sit i id p).seats l id' = u.seats l id' := by
  by_cases a : l = i
  · exact sit_pool _ _ _ _ (h a)
  · exact sit_party _ _ _ _ a

/-- The pads of a seat are fixed once they are drawn. -/
theorem Sat.pads_fixed {p} (h : Sat C s i id p) {hid : Tab (Ora₂.Ans (Γ := Γ))} (g : Grows s.key.hidden hid) :
    padsAt C hid i id p = padsAt C s.key.hidden i id p := by
  funext n
  unfold padsAt signed
  split_ifs with hn
  · congr 1
    exact sum_congr rfl fun l hl => by simp only [g.eq (h.pads n hn l hl)]
  · rfl
/-- What member `i` did in the session stays, and so do the shares. -/
structure Kept (i : Party Γ.ρ) (c c' : Late Γ) : Prop where
  set : c'.set = c.set
  order : c'.order = c.order
  taken : i ∈ c.taken → i ∈ c'.taken
  sealed : i ∈ c'.sealed ↔ i ∈ c.sealed
  vouched : c'.vouched i = c.vouched i
  shares : ∀ w ∈ c.shares, w ∈ c'.shares
theorem Kept.refl (i : Party Γ.ρ) (c : Late Γ) : Kept i c c := ⟨rfl, rfl, fun h => h, .rfl, rfl, fun _ h => h⟩
/-- The facts on a seat stay when tables grow. Each premise that holds as it stands may be left out. -/
theorem Sat.mono {p} (h : Sat C s i id p)
    (coins : ∀ c ∈ s.coin.coins id, ∃ c' ∈ s'.coin.coins id, Kept i c c' := by exact fun c hc => ⟨c, hc, .refl ..⟩)
    (joins : s.up.joins ⊆ s'.up.joins := by exact fun _ e => e) (hidden : Grows s.key.hidden s'.key.hidden := by exact fun _ _ e => e)
    (bound : Grows (V := fun _ => _) s.up.board.bound s'.up.board.bound := by exact fun _ _ e => e)
    (keyed : Grows (V := fun _ => _) s.up.board.keyed s'.up.board.keyed := by exact fun _ _ e => e)
    (tied : s.up.board.tied ⊆ s'.up.board.tied := by exact fun _ e => e) (toss : Grows s.toss.table s'.toss.table := by exact fun _ _ e => e)
    (sec : Grows (V := fun _ => _) s.sec.table s'.sec.table := by exact fun _ _ e => e)
    (tr : ∀ x ∈ s.up.tr, x ∈ s'.up.tr := by exact fun _ e => e) : Sat C s' i id p := { h with
  honest := ⟨h.honest.1, h.honest.2.1, h.honest.2.2.1, joins h.honest.2.2.2.1, h.honest.2.2.2.2⟩
  coins := by
    obtain ⟨c, hc, a₁, a₂, a₃, a₄, a₅, a₆⟩ := h.coins
    obtain ⟨c', hc', K⟩ := coins c hc
    exact ⟨c', hc', K.set.trans a₁, K.order.trans a₂, K.taken a₃, K.sealed.trans a₄, K.vouched.trans a₅,
      fun e => (a₆ e).imp fun w a => ⟨K.shares w a.1, a.2⟩⟩
  pads g hg l hl := (hidden.eq (h.pads g hg l hl)).trans_ne (h.pads g hg l hl)
  own e := ⟨(h.own e).1, fun b d hd => ((h.own e).2 b d hd).imp fun _ a => bound _ _ a⟩
  listed e := ⟨(h.listed e).1, fun l hl => let a := (h.listed e).2 l hl
    ⟨a.1, (keyed.eq a.2.1).trans_ne a.2.1, fun b d hd => (bound.eq (a.2.2 b d hd)).trans_ne (a.2.2 b d hd)⟩⟩
  linked e := let a := h.linked e
    ⟨toss _ _ a.1, fun l hl => sec _ _ (a.2.1 l hl), a.2.2.1.imp fun x b => ⟨tr x b.1, toss _ _ b.2⟩, by rw [h.pads_fixed hidden]; exact a.2.2.2⟩
  tie e := (toss.eq (h.tie e)).trans_ne (h.tie e)
  checked e := ⟨(h.checked e).1, fun l hl => ((h.checked e).2 l hl).imp fun _ a => ⟨toss _ _ a.1, tied a.2⟩⟩ }
/-- The session of a seat. -/
theorem Sat.session {p c} (h : Sat C s i id p) (hc : s.coin.coins id = some c) : c.set = p.set ∧ c.order = p.order.bare ∧ i ∈ c.taken ∧
    (i ∈ c.sealed ↔ 2 ≤ p.step) ∧ c.vouched i = (if 4 ≤ p.step then some p.view else none) ∧
    (p.step = 5 → ∃ u ∈ c.shares, ∀ g, p.mine g = linkOf p.lam (u i g).1 (u i g).2 + p.sent g) := by
  obtain ⟨c', hc', a⟩ := h.coins
  obtain rfl := Option.mem_unique hc' hc
  exact a
theorem Seats.last (R : Seats C s) {c} (hc : s.coin.coins id = some c) : c.last ∈ c.set \ C := mem_sdiff.2 (R.taken id c hc).1.2.2
/-- An honest party that vouched has a seat with this view. -/
theorem Seats.vouched (R : Seats C s) {c v} (hc : s.coin.coins id = some c) (hi : i ∉ C) (hv : c.vouched i = some v) :
    ∃ p, s.up.seats i id = some p ∧ 4 ≤ p.step ∧ p.view = v := by
  obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.1 fun e => by simp [((R.taken id c hc).2.1 i hi e).2.2] at hv
  have := ((R.sat i id p hp).session hc).2.2.2.2.1
  rw [hv] at this
  split_ifs at this with four
  exact ⟨p, hp, four, (Option.some.inj this).symm⟩
/-- A pool that an honest member has not yet listed has no complete list. -/
theorem Seats.no_list (R : Seats C s) {c} (hc : s.coin.coins id = some c) (mem : i ∈ c.set) (hi : i ∉ C)
    (h : ∀ p ∈ s.up.seats i id, p.step < 2) : s.up.lists id = none := by
  by_contra e
  obtain ⟨L, hL⟩ := Option.ne_none_iff_exists'.1 e
  obtain ⟨c', hc', a, -⟩ := (R.lists id).2 L hL
  obtain rfl : c = c' := Option.some.inj (hc.symm.trans hc')
  obtain ⟨p, hp, two, -⟩ := a i (mem_sdiff.2 ⟨mem, hi⟩)
  exact absurd (h p hp) (by omega)
/-- No shares are dealt before each honest member has vouched. -/
theorem Seats.no_shares (R : Seats C s) {c} (hc : s.coin.coins id = some c) (mem : i ∈ c.set) (hi : i ∉ C)
    (h : ∀ p ∈ s.up.seats i id, p.step < 4) : c.shares = none := by
  by_contra e
  obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.1 e
  obtain ⟨v, -, -, -, all, -⟩ := (R.taken id c hc).2.2 w hw
  obtain ⟨p, hp, four, -⟩ := R.vouched hc hi (all i (mem_sdiff.2 ⟨mem, hi⟩))
  exact absurd (h p hp) (by omega)
theorem Seats.no_real (R : Seats C s) {c} (hc : s.coin.coins id = some c) (h : c.shares = none) (n) : s.coin.real (id, n) = none :=
  by_contra fun e => by
    obtain ⟨c', hc', a, -⟩ := (R.drawn id n).1 e
    obtain rfl := Option.mem_unique hc' hc
    exact a h
theorem Seats.no_tag (R : Seats C s) (h : s.up.lists id = none) : s.toss.tags id = none := (R.lists id).1.1 h
theorem Seats.no_spins (R : Seats C s) (h : s.up.lists id = none) (b) : s.toss.spins (id, b) = none := by_contra fun e => (R.drawn id b).2 e h
/-- If all honest members vouched on one view, the list is complete. -/
theorem Seats.listed (R : Seats C s) {c v} (hc : s.coin.coins id = some c) (all : ∀ l ∈ c.set \ C, c.vouched l = some v) : s.up.lists id ≠ none := fun e => by
  obtain ⟨p, hp, four, rfl⟩ := R.vouched hc (mem_sdiff.1 (R.last hc)).2 (all _ (R.last hc))
  have set := ((R.sat _ id p hp).session hc).1
  obtain ⟨l, hl, no⟩ := R.secrets.stuck _ id p hp e fun l hl => by
    obtain ⟨p', hp', four', e'⟩ := R.vouched hc (mem_sdiff.1 hl).2 (all l (set ▸ hl))
    have := congrArg Transcript.lines e'
    simp only [Seat.view, ← ((R.sat l id p' hp').session hc).1.symm.trans set |>.symm] at this
    exact ⟨p', hp', by omega, this⟩
  exact no _ (((R.sat _ id p hp).linked (by omega)).2.1 l hl)
/-- The check holds each pool with a seat. -/
theorem Rel.pooled (h : Rel C k s t) {p c} (hp : s.up.seats i id = some p) (hc : s.coin.coins id = some c) :
    ∃ q, t.cfg.shared id = some q ∧ Pooled C s t id q c := by
  obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.1 fun e => by simpa [hp] using (h.pools.absent id).1 e i
  obtain ⟨c', hc', P⟩ := h.pools.present id q hq
  obtain rfl := Option.mem_unique hc' hc
  exact ⟨q, hq, P⟩
/-- The rounds of the simulator stay when what they read stays. -/
theorem Rel.rounds (h : Rel C k s t) (hi : i ∉ C) (seats : s'.up.seats i = s.up.seats i) (led : s'.ledger i = s.ledger i) (K : s'.key.K = s.key.K)
    (hidden : Grows s.key.hidden s'.key.hidden) (own : s'.key.own = s.key.own) (names : s'.sec.names = s.sec.names)
    (shares : ∀ id, ∀ c ∈ s.coin.coins id, ∀ w ∈ c.shares, (s'.coin.coins id).bind (·.shares) = some w) :
    t.st i = ((k, s'.ledger i, { key := ⟨0, 0, 0⟩, pair := fun l => if l ∈ C then s'.key.pair i l else 0 }),
      fun id => (s'.up.seats i id).map (roundOf C s' i id)) := by
  rw [h.parties.stand i hi, led, seats]
  simp only [KeySt.pair, K]
  refine congrArg _ (funext fun id => ?_)
  rcases hp : s.up.seats i id with _ | p
  · rfl
  have S := h.seats.sat i id p hp
  simp only [Option.map_some, roundOf, S.pads_fixed hidden, own, names]
  split_ifs with five
  · obtain ⟨c, hc, -, -, -, -, -, a⟩ := S.coins
    obtain ⟨w, hw, -⟩ := a five
    rw [shares id c hc w hw, Option.mem_def.1 hc, Option.bind_some, Option.mem_def.1 hw]
  · rfl

end Glaze.Game.Joined.Hybrid
