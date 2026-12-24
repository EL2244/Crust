import Glaze.Finer.Game.Proof.Pool.SimFrameOwn
import Glaze.Finer.Game.Proof.Pool.SimFrameShift
-- A copy of `Glaze.Game.Proof.Pool.SimCommitTools` for cells of 11 bits and more signers.
/-! # Steps that run the checks of a party once on each side -/
noncomputable section
namespace Glaze.Game.Hybrid
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
open scoped ENNReal
variable {Γ : Setting} (C : Finset (Party Γ.ρ)) (Qa Qs Qr : ℕ) (k : Public)
/-- The checks of party `i` end alike on both sides, and the relation holds with its new ledger. -/
def Done (s : Left Γ) (t : Right Γ) (i : Party Γ.ρ) (r : (Said Γ × Ledger Γ) × Vault Γ × Below Γ)
    (r' : (Said Γ × Ledger Γ) × (Rounds Γ × Stand Γ) × Game₁ Γ) : Prop :=
  r.1 = r'.1 ∧ Rel C k ((s.log, update s.1.2 i (r.1.2, r.2.1)), r.2.2)
    ((t.log, update t.st i (((t.st i).1.1, r.1.2, (t.st i).1.2.2), r'.2.1.1), r'.2.1.2), r'.2.2)
variable {C Qa Qs Qr k}
theorem Rel.ledger_eq {s : Left Γ} {t : Right Γ} (h : Rel C k s t) {i} (hi : i ∉ C) : (t.st i).1.2.1 = s.ledger i := by
  rw [h.parties.stand i hi]
theorem Rel.done {s : Left Γ} {t : Right Γ} (h : Rel C k s t) {i} (hi : i ∉ C) (y) :
    Done C k s t i ((y, s.ledger i), s.vault i, s.2) ((y, s.ledger i), ((t.st i).2, t.stand), t.2) := by
  refine ⟨rfl, ?_⟩
  simp only [← h.ledger_eq hi, Prod.mk.eta, update_eq_self]
  rw [h.ledger_eq hi]
  simp only [Prod.mk.eta, update_eq_self]
  exact h
theorem follows_within {i run x y} {g : Said Γ → Below Γ → Said₂ Γ} {f : State₂ Γ → Said Γ → Said₂ Γ}
    (hx : ∀ id l, x ≠ .pool2 id l)
    (eL : ∀ o b, lawWith (topHost C Qa Qr) (stepping k i run (.inr x) o) b =
      (lawWith (topHost C Qa Qr) (within k i run (fun _ => none) y o) b).map fun r => ((g r.1.1 r.2, r.1.2), r.2))
    (eR : ∀ st, outer i (.inr x) st = (fun r => (f st r.1, r.2)) <$> call (R := Steps.Ans Γ) (.inr (fun _ => none, y, st)))
    (eA : ∀ z, ahead i run y z = pure z)
    (main : ∀ s t, Rel C k s t → i ∉ C → Coupled (fun r r' => Done C k s t i r r' ∧ g r.1.1 r.2.2 = f (t.st i) r.1.1) 1 0
      (lawWith (opL C Qa Qr k i fun _ => none) (control k i run y (s.ledger i)) (s.vault i, s.2))
      (lawWith (opR C Qa Qs i run (t.st i).1.2.2.pair (fun _ => none) y) (control k i run y (s.ledger i)) (((t.st i).2, t.stand), t.2))) :
    Follows C Qa Qs Qr k (.step i run (.inr x)) := by
  intro s t h
  by_cases c : Runs C Qa Qs Qr s.log i run (.inr x)
  · rw [left_step C Qa Qs Qr k c, right_inner C Qa Qs Qr k (h.log ▸ c) (fun id l e => hx id l (Sum.inr.inj e))
      (f := fun r => f (t.st i) r.1) (eR _), eL, eA, lawWith_pure, PMF.pure_bind, lawWith_within, PMF.map_comp, PMF.map_comp,
      h.ledger_eq c.1]
    refine Coupled.map (coupled_mono (main s t h c.1) fun r r' ⟨⟨e, a⟩, e'⟩ => .inr ?_)
    simp only [Function.comp, ← e, e']
    exact ⟨trivial, a.logged i run x _⟩
  · rw [left_refused C Qa Qs Qr k c, right_refused C Qa Qs Qr k (h.log ▸ c)]
    exact Coupled.pure (.inr ⟨rfl, h⟩)

variable (C Qa Qs Qr k)
/-- The calls of party `i` in the last hybrid. -/
def callL (i : Party Γ.ρ) (sent : Party Γ.ρ → Option Four) :
    (y : (Bytes ⊕ Ora Γ) ⊕ Ask Γ) → Below Γ → PMF (Two (Hashes Γ) Ask.Ans y × Below Γ)
  | .inl (.inl x) => topHost C Qa Qr (.inr x)
  | .inl (.inr z) => topHost C Qa Qr (.inl (.ora z))
  | .inr a => topHost C Qa Qr (.inl (.ask i sent a))
theorem opL_eq (i sent) {y : Op Γ} (hy : ∀ id S n ct c os, y ≠ .respond id S n ct c os) (v b) : opL C Qa Qr k i sent y (v, b) =
    (lawWith (callL C Qa Qr i sent) (operate k i y v) b).map fun r => (r.1.1, r.1.2, r.2) := by
  cases y
  case respond => exact absurd rfl (hy _ _ _ _ _ _)
  all_goals
    simp only [opL, under, operating, lawWith_via]
    congr 2; funext y; rcases y with (y | y) | y <;> exact funext fun b => lawWith_call ..
theorem opG_eq (i) (y : Op Γ) (v u) : opG k i y (v, u) =
    (lawWith (callG i) (operate k i y v) u).map fun r => (r.1.1, r.1.2, r.2) := rfl
theorem opR_eq (i run pair sent x) (y : Op Γ) (a g) : opR C Qa Qs i run pair sent x y (a, g) =
    (lawWith (checkHost Qa Qs) (relay C i run pair sent x y a) g).map fun r => (r.1.1, r.1.2, r.2) := rfl
theorem law_stepping {i run x} {g : Game₁ Γ} (hi : ¬ g.1.log.Corrupt i) (hx : (model Γ Qa Qs).allows g.1.log i run (.inr x)) :
    lawWith (checkHost Qa Qs) (Game.stepping i run x) g =
      (lawWith (opG (g.1.state i).1 i) (control (g.1.state i).1 i run (.inr x) (g.1.state i).2.1) ((g.1.state i).2.2, g.1.shared, g.2)).map
        fun r => (r.1.1, ⟨g.1.log.add (.step i run (.inr x) r.1.1 []), update g.1.state i ((g.1.state i).1, r.1.2, r.2.1),
          r.2.2.1⟩, r.2.2.2) := by
  rw [Game.stepping, lawWith_map, move, lawWith_call, check_step Qa Qs ⟨hi, hx, by simp⟩, PMF.map_comp]; rfl
variable {C Qa Qs Qr k} {s : Left Γ} {t : Right Γ}
/-- The pool of a ready seat in the check. -/
theorem Rel.pool_of (h : Rel C k s t) {i id p c L} (hp : s.up.seats i id = some p) (seven : p.step = 7) (r : Ready C s id p c L) :
    ∃ q, t.cfg.shared id = some q ∧ q.set = p.set ∧ q.blocks * Γ.ρ.K = p.size ∧ q.tag = some p.seed ∧ q.entries i = some p.entries ∧
      (∀ n, q.twists n = s.toss.twists (id, n)) ∧ ∀ n, q.shares n = (s.coin.real (id, n)).map (· + moved C s.up id p.set n) := by
  obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.1 fun e => by simpa [hp] using (h.pools.absent id).1 e i
  obtain ⟨c', hc', a1, a2, a3, -, a5, a6, a7, -⟩ := h.pools.present id q hq
  obtain rfl : c' = c := Option.mem_unique hc' r.coins
  exact ⟨q, hq, a1.trans r.set, a2 ▸ r.size, a3.trans r.tag, by simp [a5, (h.seats.honest i id p hp).1, hp, seven], a6, r.set ▸ a7⟩
/-- The seat of a ready pool in a ledger. -/
theorem Seats.seat_of (h : Seats C s) {i id p} (hi : i ∉ C) (hp : (s.ledger i).pools id = some p) (tag : p.tag ≠ none) :
    ∃ p', s.up.seats i id = some p' ∧ p'.step = 7 ∧ p.set = p'.set ∧ p.blocks * Γ.ρ.K = p'.size := by
  obtain ⟨p', hp', -, a, b, c, -⟩ := h.ledger i hi id p hp
  obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 tag
  exact ⟨p', hp', (c x hx).1, a, b⟩
/-- Both sides give a block a new stage, after a step of the party over the check. -/
theorem done_staged {b z sh T} (h : Rel C k (s.1, b) ((t.log, t.st, z), { t.cfg with shared := sh }, T)) {i id p p₁ a x x₁} (hi : i ∉ C)
    (hp : (s.ledger i).pools id = some p) (hp₁ : (t.cfg.state i).2.1.pools id = some p₁) (tag : p.tag ≠ none) (ha : a < p.blocks)
    (hx : Stages C ((t.log, t.st, z), { t.cfg with shared := sh }, T) i id p.set a x x₁) {v v₁ : Vault Γ}
    (hv : v₁ = { v with pair := (t.cfg.state i).2.2.pair }) (listed : v.listed = (s.vault i).listed)
    (drawn : ∀ z, (s.vault i).drawn z ≠ none → v.drawn z ≠ none) (now : ∀ n : Fin Γ.ρ.K, v.drawn (id, number a n) ≠ none)
    {run m y y₁} (hj : joins (t.cfg.log.add (.step i run (.inr m) y₁ [])) = joins t.cfg.log)
    (hw : answers (t.cfg.log.add (.step i run (.inr m) y₁ [])) = answers t.cfg.log) :
    Done C k s t i ((y, (s.ledger i).staged id p a x), v, b) ((y, (s.ledger i).staged id p a x), ((t.st i).2, z),
      ⟨t.cfg.log.add (.step i run (.inr m) y₁ []), update t.cfg.state i (k, (t.cfg.state i).2.1.staged id p₁ a x₁, v₁), sh⟩, T) := by
  obtain ⟨key, vault⟩ := h.parties.key i hi
  have := (h.staged hi hp hp₁ tag ha hx (hv.trans (congrArg (fun π => { v with pair := π }) (congrArg Vault.pair vault))) listed drawn
    now).logged₁ i run m y₁ (hj ▸ h.logs.joins) (hw ▸ h.logs.answers)
  refine ⟨rfl, ?_⟩
  rw [← show (t.cfg.state i).1 = k from key] at this ⊢
  exact this
theorem number_lt {b B : ℕ} (h : b < B) (n : Fin Γ.ρ.K) : number b n < B * Γ.ρ.K := by
  have := n.2; have := Nat.mul_le_mul_right Γ.ρ.K (Nat.succ_le_of_lt h)
  simp only [number, Nat.succ_mul] at *; omega

end Glaze.Game.Hybrid
