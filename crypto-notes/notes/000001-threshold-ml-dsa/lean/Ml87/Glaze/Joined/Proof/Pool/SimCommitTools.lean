import Ml87.Glaze.Joined.Proof.Pool.SimScoreKeep
-- A copy of `Glaze.Joined.Proof.Pool.SimCommitTools` at the constants of ML-DSA-87.
/-! # Steps that run the checks of a party once on each side -/
noncomputable section
namespace Glaze.Game.Joined.Hybrid
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest Matrix
open Finset hiding image
open scoped ENNReal
variable {Γ : Setting} {ν : PMF (Option Trial)} (C : Finset (Party Γ.ρ)) (Qa Qs : ℕ) (k : Public)
/-- The checks of party `i` end alike on both sides, and the relation holds with its new ledger. -/
def Done (s : Left Γ ν) (t : Right Γ ν) (i : Party Γ.ρ) (r : (Said Γ × Ledger Γ) × Vault Γ × Below Γ)
    (r' : (Said Γ × Ledger Γ) × (Rounds Γ × Stand Γ) × Game₁ Γ) : Prop :=
  r.1 = r'.1 ∧ Rel C k ((s.log, update s.1.2 i (r.1.2, r.2.1)), r.2.2)
    ((t.log, update t.st i (((t.st i).1.1, r.1.2, (t.st i).1.2.2), r'.2.1.1), r'.2.1.2), r'.2.2)
variable {C Qa Qs k}
theorem Rel.ledger_eq {s : Left Γ ν} {t : Right Γ ν} (h : Rel C k s t) {i} (hi : i ∉ C) : (t.st i).1.2.1 = s.ledger i := by
  rw [h.parties.stand i hi]
theorem Rel.done {s : Left Γ ν} {t : Right Γ ν} (h : Rel C k s t) {i} (hi : i ∉ C) (y) :
    Done C k s t i ((y, s.ledger i), s.vault i, s.2) ((y, s.ledger i), ((t.st i).2, t.stand), t.2) := by
  refine ⟨rfl, ?_⟩
  simp only [← h.ledger_eq hi, Prod.mk.eta, update_eq_self]
  rw [h.ledger_eq hi]
  simp only [Prod.mk.eta, update_eq_self]
  exact h
theorem follows_within {i run x y} {g : Said Γ → Below Γ → Said₂ Γ} {f : Said Γ × State₂ Γ → Said₂ Γ}
    (hx : ∀ id l, x ≠ .toss id l) (hx' : ∀ id S B, x ≠ .list id S B)
    (eL : ∀ o b, lawWith (topHost ν C Qa) (stepping k i run (.inr x) o) b =
      (lawWith (topHost ν C Qa) (within k i run (fun _ => true) y o) b).map fun r => ((g r.1.1 r.2, r.1.2), r.2))
    (eR : ∀ st, outer i (.inr x) st = (fun r => (f r, r.2)) <$> call (R := Steps.Ans Γ) (.inr (fun _ => true, y, st)))
    (eA : ∀ z, ahead i run y z = pure z)
    (said : ∀ y (s : Left Γ ν) (st : State₂ Γ), (st.2 = fun id => (s.up.seats i id).map (roundOf C s i id)) → g y s.2 = f (y, st))
    (main : ∀ (s : Left Γ ν) t, Rel C k s t → i ∉ C → Coupled (Done C k s t i) 1 0
      (lawWith (opL ν C Qa k i fun _ => true) (control k i run y (s.ledger i)) (s.vault i, s.2))
      (lawWith (opR ν C Qa Qs i run (t.st i).1.2.2.pair (fun _ => true) y) (control k i run y (s.ledger i)) (((t.st i).2, t.stand), t.2))) :
    Follows ν C Qa Qs k (.step i run (.inr x)) := by
  intro s t h
  by_cases c : Runs C Qa Qs s.log i run (.inr x)
  · rw [left_step C Qa Qs k c, right_inner C Qa Qs k (h.log ▸ c) (fun id l e => hx id l (Sum.inr.inj e)) (eR _), eL, eA, lawWith_pure, PMF.pure_bind,
      lawWith_within, PMF.map_comp, PMF.map_comp, h.ledger_eq c.1]
    refine Coupled.map (coupled_mono (main s t h c.1) fun r r' ⟨e, a⟩ => .inr ?_)
    have e' := said r.1.1 _ _ (congrArg Prod.snd (a.parties.stand i c.1))
    simp only [Right.st, update_self] at e'
    simp only [Function.comp, ← e, e']
    exact ⟨trivial, a.logged i run x _ fun id S B e => absurd e (hx' id S B)⟩
  · rw [left_refused C Qa Qs k c, right_refused C Qa Qs k (h.log ▸ c)]
    exact Coupled.pure (.inr ⟨rfl, h⟩)

variable (ν C Qa Qs k)
/-- The calls of party `i` in the last hybrid. -/
def callL (i : Party Γ.ρ) (sent : Party Γ.ρ → Bool) :
    (y : (Bytes ⊕ Ora Γ) ⊕ Ask Γ) → Below Γ → PMF (Two (Hashes Γ) Ask.Ans y × Below Γ)
  | .inl (.inl x) => topHost ν C Qa (.inr x)
  | .inl (.inr z) => topHost ν C Qa (.inl (.ora z))
  | .inr a => topHost ν C Qa (.inl (.ask i sent a))
theorem opL_eq (i sent) {y : Op Γ} (hy : ∀ id S n ct l c os ls, y ≠ .respond id S n ct l c os ls) (v b) : opL ν C Qa k i sent y (v, b) =
    (lawWith (callL ν C Qa i sent) (operate k i y v) b).map fun r => (r.1.1, r.1.2, r.2) := by
  cases y
  case respond => exact absurd rfl (hy _ _ _ _ _ _ _ _)
  all_goals
    simp only [opL, under, operating, lawWith_via]
    congr 2; funext y; rcases y with (y | y) | y <;> exact funext fun b => lawWith_call ..
theorem opG_eq (i) (y : Op Γ) (v u) : opG k i y (v, u) =
    (lawWith (callG i) (operate k i y v) u).map fun r => (r.1.1, r.1.2, r.2) := rfl
theorem opR_eq (i run pair sent x) (y : Op Γ) (a g) : opR ν C Qa Qs i run pair sent x y (a, g) =
    (lawWith (checkHost Qa Qs) (relay ν C i run pair sent x y a) g).map fun r => (r.1.1, r.1.2, r.2) := rfl
theorem law_stepping {i run x} {g : Game₁ Γ} (hi : ¬ g.1.log.Corrupt i) (hx : (model Γ Qa Qs).allows g.1.log i run (.inr x)) :
    lawWith (checkHost Qa Qs) (Joined.stepping i run x) g =
      (lawWith (opG (g.1.state i).1 i) (control (g.1.state i).1 i run (.inr x) (g.1.state i).2.1) ((g.1.state i).2.2, g.1.shared, g.2)).map
        fun r => (r.1.1, ⟨g.1.log.add (.step i run (.inr x) r.1.1 []), update g.1.state i ((g.1.state i).1, r.1.2, r.2.1),
          r.2.2.1⟩, r.2.2.2) := by
  rw [Joined.stepping, lawWith_map, move, lawWith_call, check_step Qa Qs ⟨hi, hx, by simp⟩, PMF.map_comp]; rfl
variable {ν C Qa Qs k} {s : Left Γ ν} {t : Right Γ ν}
/-- Both sides read the oracles alike, and the table then holds what they read. -/
theorem Rel.reads {α β γ : Type} {Post : α × Vault Γ × Below Γ → β × (Rounds Γ × Stand Γ) × Game₁ Γ → Prop} (h : Rel C k s t) {p : Reads Γ γ} (sure : Sure p)
    {f : γ → Code Γ α} {f' : γ → Code Γ β} {i run pair sent x v a} (c : ∀ y T, Rel C k (s.1, fill s.2 (T, s.coin.real)) (t.1, t.cfg, T) → Fixed p y T →
      Coupled Post 1 0 (lawWith (opL ν C Qa k i sent) (f y) (v, fill s.2 (T, s.coin.real))) (lawWith (opR ν C Qa Qs i run pair sent x) (f' y) (a, t.cfg, T))) :
    Coupled Post 1 0 (lawWith (opL ν C Qa k i sent) (p.via asOp >>= f) (v, s.2)) (lawWith (opR ν C Qa Qs i run pair sent x) (p.via asOp >>= f') (a, t.2)) := by
  rw [lawWith_seq, lawWith_seq, ← h.fill_self, left_reads, relay_reads, PMF.bind_map, PMF.bind_map]
  refine Coupled.bind' (coupled_self _) ?_
  rintro r _ ⟨rfl, hr⟩
  exact c _ _ (h.filled (replay laws sure.out _ r hr).1) (replay laws sure.out _ r hr).2
theorem Seats.begun (h : Seats C s) {i id p b} (hi : i ∉ C) (hp : (s.ledger i).pools id = some p) (hb : p.stage b ≠ .fresh) :
    Begun s (s.vault i) id p b (p.stage b) := let ⟨_, _, _, _, _, _, _, _, a⟩ := h.ledger i hi id p hp; a b hb
/-- A stage with no scores in it. -/
theorem Begun.plain {v id p b x} (a : Begun s v id p b x) {y} (h : ∀ v kept o, y ≠ .scored v kept o := by rintro _ _ _ ⟨⟩)
    (h' : ∀ ct n z os ℓ, y ≠ .proved ct n z os ℓ := by rintro _ _ _ _ _ ⟨⟩) : Begun s v id p b y :=
  ⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1, fun _ _ _ e => absurd e (h _ _ _), fun _ _ _ _ _ e => absurd e (h' _ _ _ _ _)⟩
/-- Both sides give a block a new stage, after a step of the party over the check. -/
theorem done_staged {b st z sh T i rs} (h : Rel C k (s.1, b) ((t.log, st, z), { t.cfg with shared := sh }, T)) (e : st = update t.st i ((t.st i).1, rs))
    {id p p₁ a x x₁} (hi : i ∉ C) (hp : (s.ledger i).pools id = some p) (hp₁ : (t.cfg.state i).2.1.pools id = some p₁) (hx : Stages x x₁) {v v₁ : Vault Γ}
    (hv : v₁ = { v with pair := (t.cfg.state i).2.2.pair }) (listed : v.listed = (s.vault i).listed)
    (drawn : ∀ z, (s.vault i).drawn z ≠ none → v.drawn z ≠ none) (now : Begun (ν := ν) (s.1, b) v id p a x)
    {run m y y₁} (hj : joins (t.cfg.log.add (.step i run (.inr m) y₁ [])) = joins t.cfg.log)
    (hw : answers (t.cfg.log.add (.step i run (.inr m) y₁ [])) = answers t.cfg.log) :
    Done C k s t i ((y, (s.ledger i).staged id p a x), v, b) ((y, (s.ledger i).staged id p a x), (rs, z),
      ⟨t.cfg.log.add (.step i run (.inr m) y₁ []), update t.cfg.state i (k, (t.cfg.state i).2.1.staged id p₁ a x₁, v₁), sh⟩, T) := by
  obtain ⟨key, vault⟩ := h.parties.key i hi
  have := (h.staged hi hp hp₁ hx (hv.trans (congrArg (fun π => { v with pair := π }) (congrArg Vault.pair vault))) listed drawn
    now).logged₁ i run m y₁ (hj ▸ h.logs.joins) (hw ▸ h.logs.answers)
  refine ⟨rfl, ?_⟩
  rw [← show (t.cfg.state i).1 = k from key] at this ⊢
  subst e
  simpa only [Right.st, update_self, update_idem] using this
/-- A refusal that uses the block up, with no step of the party over the check. -/
theorem Rel.done_used (h : Rel C k s t) {i id p b} (hi : i ∉ C) (hp : (s.ledger i).pools id = some p) (hb : p.stage b matches .scored .. | .proved ..) (y) :
    Done C k s t i ((y, (s.ledger i).staged id p b .used), s.vault i, s.2) ((y, (s.ledger i).staged id p b .used), ((t.st i).2, t.stand), t.2) := by
  obtain ⟨p₁, hp₁, -, -, -, stage⟩ := h.parties.held₁ hi hp
  have := h.staged (b := b) (x := .used) (x₁ := p₁.stage b) hi hp hp₁ (.inr ⟨rfl, fun v e => by
    rcases stage b with c | ⟨c, -⟩
    · rw [← c, e] at hb; cases hb
    · rw [c] at hb; cases hb⟩) (h.parties.key i hi).2 rfl (fun _ e => e) (h.seats.begun hi hp fun e => by rw [e] at hb; cases hb).plain
  rw [Ledger.staged_self hp₁] at this
  simp only [Prod.mk.eta, update_eq_self] at this
  exact ⟨rfl, this⟩
theorem Stages.eq {x y : Stage Γ} (h : Stages x y) (ne : x ≠ .used) : y = x := h.resolve_right fun e => ne e.1

end Glaze.Game.Joined.Hybrid
