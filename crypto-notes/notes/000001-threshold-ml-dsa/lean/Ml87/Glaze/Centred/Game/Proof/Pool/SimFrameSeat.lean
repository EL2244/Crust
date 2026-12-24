import Ml87.Glaze.Centred.Game.Proof.Pool.SimTools
-- A copy of `Glaze.Centred.Game.Proof.Pool.SimFrameSeat` at the constants of ML-DSA-87.
/-! # What a change in one pool leaves as it is -/
noncomputable section
namespace Glaze.Game.Hybrid
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
open scoped ENNReal
variable {Γ : Setting} {C : Finset (Party Γ.ρ)} {k : Public} {s : Left Γ} {t t' : Right Γ} {u u' : Up Γ} {i : Party Γ.ρ} {id id' : B32}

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

/-- The two states agree on the pool. -/
structure Up.Agree (id : B32) (u u' : Up Γ) : Prop where
  seats : ∀ l, u'.seats l id = u.seats l id
  lists : u'.lists id = u.lists id
  bound : ∀ l r, u'.board.bound (id, l, r) = u.board.bound (id, l, r)
namespace Up.Agree
variable (h : Up.Agree id u u')
include h
theorem leaf : u'.leaf id = u.leaf id := by funext l n; simp only [Up.leaf, h.lists, h.bound]
theorem due : u'.due C id = u.due C id := by funext S named n; simp only [Up.due, h.seats]
theorem sound : u'.Sound C id = u.Sound C id := by funext p named; simp only [Up.Sound, h.seats, h.lists, h.due]
theorem moved : moved C u' id = moved C u id := by funext S n l; simp only [Hybrid.moved, h.seats]
end Up.Agree

theorem shift_congr (shared : t'.cfg.shared id = t.cfg.shared id) (coins : t'.stand.ideal.coins id = t.stand.ideal.coins id)
    (held : ∀ l, t'.stand.held (id, l) = t.stand.held (id, l)) (lists : t'.stand.lists id = t.stand.lists id)
    (bound : ∀ l r, t'.stand.ideal.bound (id, l, r) = t.stand.ideal.bound (id, l, r)) : t'.Shift C id = t.Shift C id := by
  funext n x; simp only [Right.Shift, shiftOf, Stand.leaf, shared, coins, held, lists, bound]
theorem Stages.mono {S B b x y} (h : ∀ n z, t.Shift C id n z → t'.Shift C id n z) (a : Stages C t i id S B b x y) :
    Stages C t' i id S B b x y := by
  cases x
  case scored => obtain ⟨o, e, a⟩ := a; exact ⟨o, e, fun n c => let ⟨m, z, v, w⟩ := a n c; ⟨m, z, h _ _ v, w⟩⟩
  case proved => obtain ⟨m, z, v, w⟩ := a; exact ⟨m, z, h _ _ v, w⟩
  all_goals exact a
theorem Parties.pools_mono (R : Parties C k s t) (hi : i ∉ C) (h : ∀ n z, t.Shift C id n z → t'.Shift C id n z) :
    Option.Rel (fun h h₁ : Held Γ => h₁.set = h.set ∧ h₁.order = h.order ∧ h₁.tag = h.tag ∧
      ∀ b, Stages C t' i id h.set h.order b (h.stage b) (h₁.stage b)) ((s.ledger i).pools id) ((t.cfg.state i).2.1.pools id) := by
  have := R.pools i hi id
  generalize (s.ledger i).pools id = a, (t.cfg.state i).2.1.pools id = b at this
  cases this with
  | none => exact .none
  | some r => exact .some ⟨r.1, r.2.1, r.2.2.1, fun b => (r.2.2.2 b).mono h⟩
/-- The coin of a seat is fixed once its shares and pads are drawn. -/
theorem Seats.coin_fixed (R : Seats C s) {p} (h : s.up.seats i id = some p) {c : CoinSt Γ} {hid : Tab (Ora₂.Ans (Γ := Γ))}
    (shares : ∀ a ∈ s.coin.coins id, a.shares ≠ none → (c.coins id).bind (·.shares) = a.shares)
    (grow : ∀ z v, s.key.hidden z = some v → hid z = some v) : coinOf C c hid i id p = coinOf C s.coin s.key.hidden i id p := by
  obtain ⟨-, -, -, a, ha, -, -, -, sh, read⟩ := R.honest i id p h
  funext n
  unfold coinOf
  split_ifs with lt
  · rw [shares a ha sh, Option.mem_def.1 ha, Option.bind_some]
    refine congrArg _ (sum_congr rfl fun l hl => ?_)
    obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 (read n lt l hl)
    simp only [hv, grow _ _ hv]
  · rfl
/-- A pool that an honest member has not yet listed has no complete list. -/
theorem Seats.no_list (R : Seats C s) {c} (hc : s.coin.coins id = some c) (mem : i ∈ c.set) (hi : i ∉ C)
    (h : ∀ p ∈ s.up.seats i id, p.step < 2) : s.up.lists id = none := by
  by_contra e
  obtain ⟨L, hL⟩ := Option.ne_none_iff_exists'.1 e
  obtain ⟨c', hc', a, -⟩ := (R.lists id).2 L hL
  obtain rfl : c = c' := Option.some.inj (hc.symm.trans hc')
  obtain ⟨p, hp, two, -⟩ := a i (mem_sdiff.2 ⟨mem, hi⟩)
  exact absurd (h p hp) (by omega)
section
variable (h : s.up.lists id = none)
include h
theorem Seats.no_tag (R : Seats C s) : s.toss.tags id = none := (R.lists id).1.1 h
theorem Seats.no_real (R : Seats C s) (n) : s.coin.real (id, n) = none := by_contra fun e => (R.drawn id n (.inl e)).1 h
theorem Seats.no_twists (R : Seats C s) (n) : s.toss.twists (id, n) = none := by_contra fun e => (R.drawn id n (.inr e)).1 h
theorem Seats.not_ready (R : Seats C s) {l p} (e : s.up.seats l id = some p) : p.step ≠ 7 := fun a => by
  have := (R.ready l id p e a).1; rw [R.no_tag h] at this; cases this
theorem Rel.no_shift (R : Rel C k s t) (n x) : ¬ t.Shift C id n x := fun ⟨q, hq, v, hv, _⟩ => by
  obtain ⟨c, -, -, -, -, -, -, -, a, -⟩ := R.pools.present id q hq
  rw [a n, R.seats.no_real h] at hv; cases hv
end

end Glaze.Game.Hybrid
