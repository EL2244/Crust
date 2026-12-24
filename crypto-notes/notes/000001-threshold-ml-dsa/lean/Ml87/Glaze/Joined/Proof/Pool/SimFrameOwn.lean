import Ml87.Glaze.Joined.Proof.Pool.SimFrameRead
-- A copy of `Glaze.Joined.Proof.Pool.SimFrameOwn` at the constants of ML-DSA-87.
/-! # Changes of the logs, of a ledger and of a vault keep the relation -/
noncomputable section
namespace Glaze.Game.Joined.Hybrid
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest Matrix
open Finset hiding image
open scoped ENNReal
variable {Γ : Setting} {ν : PMF (Option Trial)} {C : Finset (Party Γ.ρ)} {k : Public} {s : Left Γ ν} {t : Right Γ ν}
theorem Runs.files {Qa Qs i run x} {w : Log (pooled Γ ν)} (h : Runs C Qa Qs w i run (.inr x)) :
    ∀ id S B, x = .list id S B → ∀ p ∈ joins₂ w, p.2.sn = B.sn → p.2.file = B.file := by
  rintro id S B rfl p hp
  obtain ⟨e, he, a⟩ := List.mem_filterMap.1 hp
  refine h.2.1.2 p (List.mem_filterMap.2 ⟨e, he, ?_⟩)
  split at a
  exacts [a, by cases a]
/-- A message to a party enters the log of the game with the pool, on both sides. -/
theorem Rel.logged (h : Rel C k s t) (i run x y)
    (files : ∀ id S B, x = .list id S B → ∀ p ∈ joins₂ s.log, p.2.sn = B.sn → p.2.file = B.file := by rintro _ _ _ ⟨⟩) :
    Rel C k ((s.log.add (.step i run (.inr x) y []), s.1.2), s.2) ((t.log.add (.step i run (.inr x) y []), t.1.2), t.2) where
  log := congrArg (Log.add · _) h.log
  logs := { h.logs with
    corrupt l := by simpa [Log.Corrupt, Log.add, Left.log] using h.logs.corrupt l
    started l r c := by simpa [Log.Started, Log.add, Left.log] using h.logs.started l r c
    noted l r c := ⟨(h.logs.noted l r c).1, fun ⟨x', o, n, e, hn⟩ => by
      rcases List.mem_cons.1 e with e | e
      · cases e; cases hn
      · exact (h.logs.noted l r c).2 ⟨x', o, n, e, hn⟩⟩
    joins _ e := List.mem_toFinset.2 (((List.sublist_cons_self ..).filterMap _).subset (List.mem_toFinset.1 (h.logs.joins e)))
    answers _ e := List.mem_toFinset.2 (((List.sublist_cons_self ..).filterMap _).subset (List.mem_toFinset.1 (h.logs.answers e)))
    upper := h.logs.upper.trans ((List.sublist_cons_self ..).filterMap _)
    files := by
      cases x
      case list id S B =>
        refine List.forall_mem_cons.2 ⟨List.forall_mem_cons.2 ⟨fun _ => rfl, fun p hp e => (files _ _ _ rfl p hp e.symm).symm⟩, fun p hp =>
          List.forall_mem_cons.2 ⟨files _ _ _ rfl p hp, h.logs.files p hp⟩⟩
      all_goals exact h.logs.files }
  tables := { h.tables with }
  seats := { h.seats with sat i id p hp := { h.seats.sat i id p hp with } }
  parties := { h.parties with }
  pools := ⟨h.pools.absent, fun id q hq => (h.pools.present id q hq).imp fun _ a => ⟨a.1, { a.2 with }⟩⟩
  good := h.good
/-- A message to a party enters the log of the game over the check. -/
theorem Rel.logged₁ (h : Rel C k s t) (i run x y)
    (hj : joins (t.cfg.log.add (.step i run (.inr x) y [])) ⊆ (joins₂ s.log).toFinset)
    (ha : answers (t.cfg.log.add (.step i run (.inr x) y [])) ⊆ (answers₂ s.log).toFinset) :
    Rel C k s (t.1, { t.cfg with log := t.cfg.log.add (.step i run (.inr x) y []) }, t.table) where
  log := h.log
  logs := { h.logs with
    corrupt l := by simpa [Log.Corrupt, Log.add, Right.cfg] using h.logs.corrupt l
    started l r c := by simpa [Log.Started, Log.add, Right.cfg] using h.logs.started l r c
    noted l r c := ⟨fun ⟨x', o, n, e, hn⟩ => by
      rcases List.mem_cons.1 e with e | e
      · cases e; cases hn
      · exact (h.logs.noted l r c).1 ⟨x', o, n, e, hn⟩, (h.logs.noted l r c).2⟩
    joins := hj
    answers := ha }
  tables := { h.tables with }
  seats := h.seats
  parties := { h.parties with }
  pools := ⟨h.pools.absent, fun id q hq => (h.pools.present id q hq).imp fun _ a => ⟨a.1, { a.2 with }⟩⟩
  good := h.good
/-- What the relation holds of a block that is not fresh, for the vault `v`. -/
def Begun (s : Left Γ ν) (v : Vault Γ) (id : Sid) (h : Held Γ) (b : ℕ) (x : Stage Γ) : Prop :=
  h.tag ≠ none ∧ b < h.order.blocks ∧ s.toss.spins (id, b) ≠ none ∧ (∀ n : Fin h.order.K, v.drawn (id, h.order.number b n) ≠ none) ∧
    (∀ v kept o, x = .scored v kept o → ∀ n, kept n ≠ none → n < h.order.K ∧ s.coin.real (id, h.order.number b n) ≠ none) ∧
    ∀ ct n y os ℓ, x = .proved ct n y os ℓ → n < h.order.K ∧ s.coin.real (id, h.order.number b n) ≠ none
/-- Party `i` gets new ledgers and a new vault. -/
theorem Rel.own (h : Rel C k s t) {i} (hi : i ∉ C) {l l₁ : Ledger Γ} {v v₁ : Vault Γ} (hv : v₁ = { v with pair := s.key.pair i })
    (approved : l₁.approved = l.approved)
    (pools : ∀ id, Option.Rel (fun h h₁ : Held Γ => h₁.set = h.set ∧ h₁.order = h.order ∧ h₁.tag = h.tag ∧
      ∀ b, Stages (h.stage b) (h₁.stage b)) (l.pools id) (l₁.pools id))
    (ledger : ∀ id, ∀ h ∈ l.pools id, ∃ p ∈ s.up.seats i id, 1 ≤ p.step ∧ h.set = p.set ∧ h.order = p.order ∧
      (∀ x ∈ h.tag, p.step = 5 ∧ x = p.seed) ∧ (∀ n, p.entries n = (v.listed (id, n)).map (·.1)) ∧ (∀ n < h.order.size, v.listed (id, n) ≠ none) ∧
      ∀ b, h.stage b ≠ .fresh → Begun s v id h b (h.stage b))
    (entered : ∀ id, ∀ p ∈ s.up.seats i id, 1 ≤ p.step ↔ l.pools id ≠ none) :
    Rel C k ((s.log, update s.1.2 i (l, v)), s.2)
      ((t.log, update t.st i (((t.st i).1.1, l, (t.st i).1.2.2), (t.st i).2), t.stand),
        { t.cfg with state := update t.cfg.state i ((t.cfg.state i).1, l₁, v₁) }, t.table) where
  log := h.log
  logs := h.logs
  tables := { h.tables with }
  seats := { h.seats with
    sat i id p hp := { h.seats.sat i id p hp with }
    ledger j hj := by
      by_cases e : j = i
      · subst e; simp only [Left.ledger, Left.vault, update_self]; exact ledger
      · simpa only [Left.ledger, Left.vault, update_of_ne e] using h.seats.ledger j hj
    entered j := by
      by_cases e : j = i
      · subst e; simpa only [Left.ledger, update_self] using entered
      · simpa only [Left.ledger, update_of_ne e] using h.seats.entered j }
  parties := {
    stand j hj := by
      by_cases e : j = i
      · subst e; simp only [Right.st, Left.ledger, update_self, show t.1.2.1 j = _ from h.parties.stand j hj]; rfl
      · simp only [Right.st, Left.ledger, update_of_ne e]; exact h.parties.stand j hj
    key j hj := by
      by_cases e : j = i
      · subst e; simpa only [Right.cfg, Left.vault, update_self] using ⟨(h.parties.key j hj).1, hv⟩
      · simpa only [Right.cfg, Left.vault, update_of_ne e] using h.parties.key j hj
    approved j hj := by
      by_cases e : j = i
      · subst e; simpa only [Right.cfg, Left.ledger, update_self] using approved
      · simpa only [Right.cfg, Left.ledger, update_of_ne e] using h.parties.approved j hj
    pools j hj := by
      by_cases e : j = i
      · subst e; simp only [Right.cfg, Left.ledger, update_self]; exact pools
      · simp only [Right.cfg, Left.ledger, update_of_ne e]; exact h.parties.pools j hj }
  pools := ⟨h.pools.absent, fun id q hq => (h.pools.present id q hq).imp fun _ a => ⟨a.1, { a.2 with }⟩⟩
  good := h.good
/-- The pool of an honest party at the party over the check. -/
theorem Parties.held₁ (h : Parties C k s t) {i id p} (hi : i ∉ C) (hp : (s.ledger i).pools id = some p) :
    ∃ p₁, (t.cfg.state i).2.1.pools id = some p₁ ∧ p₁.set = p.set ∧ p₁.order = p.order ∧ p₁.tag = p.tag ∧
      ∀ b, Stages (p.stage b) (p₁.stage b) := by
  have := h.pools i hi id
  rw [hp] at this
  generalize (t.cfg.state i).2.1.pools id = o at this
  cases this with | some r => exact ⟨_, rfl, r⟩
theorem Ledger.staged_self {l : Ledger Γ} {id p} (h : l.pools id = some p) (b) : l.staged id p b (p.stage b) = l := by
  simp only [Ledger.staged, update_eq_self]; rw [← h, update_eq_self]
theorem Begun.mono {v v' : Vault Γ} {id h b x} (a : Begun s v id h b x) (drawn : ∀ z, v.drawn z ≠ none → v'.drawn z ≠ none) : Begun s v' id h b x :=
  ⟨a.1, a.2.1, a.2.2.1, fun n => drawn _ (a.2.2.2.1 n), a.2.2.2.2⟩
/-- A block of party `i` gets a new stage on both sides. -/
theorem Rel.staged (h : Rel C k s t) {i id p p₁ b x x₁} (hi : i ∉ C) (hp : (s.ledger i).pools id = some p)
    (hp₁ : (t.cfg.state i).2.1.pools id = some p₁) (hx : Stages x x₁) {v v₁ : Vault Γ} (hv : v₁ = { v with pair := s.key.pair i })
    (listed : v.listed = (s.vault i).listed) (drawn : ∀ z, (s.vault i).drawn z ≠ none → v.drawn z ≠ none) (now : Begun s v id p b x) :
    Rel C k ((s.log, update s.1.2 i ((s.ledger i).staged id p b x, v)), s.2)
      ((t.log, update t.st i (((t.st i).1.1, (s.ledger i).staged id p b x, (t.st i).1.2.2), (t.st i).2), t.stand),
        { t.cfg with state := update t.cfg.state i ((t.cfg.state i).1, (t.cfg.state i).2.1.staged id p₁ b x₁, v₁) }, t.table) := by
  obtain ⟨p', hp', a1, a2, a3, a4⟩ := h.parties.held₁ hi hp
  obtain rfl := Option.mem_unique hp₁ hp'
  refine h.own hi hv (h.parties.approved i hi) (fun id' => ?_) (fun id' h' hh => ?_) (fun id' q hq => ?_) <;> by_cases e : id' = id
  · subst e
    simp only [Ledger.staged, update_self]
    refine .some ⟨a1, a2, a3, fun b' => ?_⟩
    by_cases e : b' = b
    · subst e; simpa only [update_self] using hx
    · simpa only [update_of_ne e] using a4 b'
  · simpa only [Ledger.staged, update_of_ne e] using h.parties.pools i hi id'
  · subst e
    obtain rfl := Option.mem_unique hh (update_self ..)
    obtain ⟨q, hq, b1, b2, b3, b4, b5, b6, b7⟩ := h.seats.ledger i hi id' p hp
    refine ⟨q, hq, b1, b2, b3, b4, listed ▸ b5, listed ▸ b6, fun b' hb' => ?_⟩
    by_cases e : b' = b
    · subst e; simp only [update_self]; exact now
    · simp only [update_of_ne e] at hb' ⊢; exact Begun.mono (b7 b' hb') drawn
  · obtain ⟨q, hq, b1, b2, b3, b4, b5, b6, b7⟩ := h.seats.ledger i hi id' h' ((update_of_ne e ..).symm.trans hh)
    exact ⟨q, hq, b1, b2, b3, b4, listed ▸ b5, listed ▸ b6, fun b' hb' => Begun.mono (b7 b' hb') drawn⟩
  · subst e; simpa [Ledger.staged, hp] using h.seats.entered i id' q hq
  · simpa only [Ledger.staged, update_of_ne e] using h.seats.entered i id' q hq

end Glaze.Game.Joined.Hybrid
