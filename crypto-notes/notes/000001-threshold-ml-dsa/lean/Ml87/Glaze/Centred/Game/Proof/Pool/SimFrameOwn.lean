import Ml87.Glaze.Centred.Game.Proof.Pool.SimFrameRead
-- A copy of `Glaze.Centred.Game.Proof.Pool.SimFrameOwn` at the constants of ML-DSA-87.
/-! # Changes of the logs, of a ledger and of a vault keep the relation -/
noncomputable section
namespace Glaze.Game.Hybrid
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
open scoped ENNReal
variable {Γ : Setting} {C : Finset (Party Γ.ρ)} {k : Public} {s : Left Γ} {t : Right Γ}
/-- A message to a party enters the log of the game with the pool, on both sides. -/
theorem Rel.logged (h : Rel C k s t) (i run x y) :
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
    upper := h.logs.upper.trans ((List.sublist_cons_self ..).filterMap _) }
  tables := { h.tables with }
  seats := { h.seats with }
  parties := { h.parties with }
  pools := { h.pools with }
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
  pools := { h.pools with }
  good := h.good
/-- Party `i` gets new ledgers and a new vault. -/
theorem Rel.own (h : Rel C k s t) {i} (hi : i ∉ C) {l l₁ : Ledger Γ} {v v₁ : Vault Γ} (hv : v₁ = { v with pair := s.key.pair i })
    (approved : l₁.approved = l.approved)
    (pools : ∀ id, Option.Rel (fun h h₁ : Held Γ => h₁.set = h.set ∧ h₁.order = h.order ∧ h₁.tag = h.tag ∧
      ∀ b, Stages C t i id h.set h.order b (h.stage b) (h₁.stage b)) (l.pools id) (l₁.pools id))
    (ledger : ∀ id, ∀ h ∈ l.pools id, ∃ p ∈ s.up.seats i id, 1 ≤ p.step ∧ h.set = p.set ∧ h.order = p.order ∧
      (∀ x ∈ h.tag, p.step = 7 ∧ x = p.seed) ∧ ∀ b, h.stage b ≠ .fresh → h.tag ≠ none ∧ b < h.order.blocks)
    (entered : ∀ id p, s.up.seats i id = some p → (1 ≤ p.step ↔ l.pools id ≠ none))
    (vault : ∀ id, ∀ h ∈ l.pools id, (∀ n < h.order.size, v.listed (id, n) ≠ none) ∧
      ∀ b, h.stage b ≠ .fresh → ∀ n : Fin h.order.K, v.drawn (id, h.order.number b n) ≠ none) :
    Rel C k ((s.log, update s.1.2 i (l, v)), s.2)
      ((t.log, update t.st i (((t.st i).1.1, l, (t.st i).1.2.2), (t.st i).2), t.stand),
        { t.cfg with state := update t.cfg.state i ((t.cfg.state i).1, l₁, v₁) }, t.table) where
  log := h.log
  logs := h.logs
  tables := { h.tables with }
  seats := { h.seats with
    ledger j hj := by
      by_cases e : j = i
      · subst e; simpa only [Left.ledger, update_self] using ledger
      · simpa only [Left.ledger, update_of_ne e] using h.seats.ledger j hj
    entered j := by
      by_cases e : j = i
      · subst e; simpa only [Left.ledger, update_self] using entered
      · simpa only [Left.ledger, update_of_ne e] using h.seats.entered j
    vault j hj := by
      by_cases e : j = i
      · subst e; simpa only [Left.ledger, Left.vault, update_self] using vault
      · simpa only [Left.ledger, Left.vault, update_of_ne e] using h.seats.vault j hj }
  parties := { h.parties with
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
  pools := { h.pools with }
  good := h.good
/-- The pool of an honest party at the party over the check. -/
theorem Parties.held₁ (h : Parties C k s t) {i id p} (hi : i ∉ C) (hp : (s.ledger i).pools id = some p) :
    ∃ p₁, (t.cfg.state i).2.1.pools id = some p₁ ∧ p₁.set = p.set ∧ p₁.order = p.order ∧ p₁.tag = p.tag ∧
      ∀ b, Stages C t i id p.set p.order b (p.stage b) (p₁.stage b) := by
  have := h.pools i hi id
  rw [hp] at this
  generalize (t.cfg.state i).2.1.pools id = o at this
  cases this with | some r => exact ⟨_, rfl, r⟩
theorem Ledger.staged_self {l : Ledger Γ} {id p} (h : l.pools id = some p) (b) : l.staged id p b (p.stage b) = l := by
  simp only [Ledger.staged, update_eq_self]; rw [← h, update_eq_self]
/-- A block of party `i` gets a new stage on both sides. -/
theorem Rel.staged (h : Rel C k s t) {i id p p₁ b x x₁} (hi : i ∉ C) (hp : (s.ledger i).pools id = some p)
    (hp₁ : (t.cfg.state i).2.1.pools id = some p₁) (tag : p.tag ≠ none) (hb : b < p.order.blocks) (hx : Stages C t i id p.set p.order b x x₁)
    {v v₁ : Vault Γ} (hv : v₁ = { v with pair := s.key.pair i }) (listed : v.listed = (s.vault i).listed)
    (drawn : ∀ z, (s.vault i).drawn z ≠ none → v.drawn z ≠ none) (now : ∀ n : Fin p.order.K, v.drawn (id, p.order.number b n) ≠ none) :
    Rel C k ((s.log, update s.1.2 i ((s.ledger i).staged id p b x, v)), s.2)
      ((t.log, update t.st i (((t.st i).1.1, (s.ledger i).staged id p b x, (t.st i).1.2.2), (t.st i).2), t.stand),
        { t.cfg with state := update t.cfg.state i ((t.cfg.state i).1, (t.cfg.state i).2.1.staged id p₁ b x₁, v₁) }, t.table) := by
  obtain ⟨p', hp', a1, a2, a3, a4⟩ := h.parties.held₁ hi hp
  obtain rfl := Option.mem_unique hp₁ hp'
  refine h.own hi hv (h.parties.approved i hi) (fun id' => ?_) (fun id' h' hh => ?_) (fun id' q hq => ?_) (fun id' h' hh => ?_) <;>
    by_cases e : id' = id
  · subst e
    simp only [Ledger.staged, update_self]
    refine .some ⟨a1, a2, a3, fun b' => ?_⟩
    by_cases e : b' = b
    · subst e; simpa only [update_self] using hx
    · simpa only [update_of_ne e] using a4 b'
  · simpa only [Ledger.staged, update_of_ne e] using h.parties.pools i hi id'
  · subst e
    obtain rfl := Option.mem_unique hh (update_self ..)
    obtain ⟨q, hq, b1, b2, b3, b4, b5⟩ := h.seats.ledger i hi id' p hp
    refine ⟨q, hq, b1, b2, b3, b4, fun b' hb' => ⟨tag, ?_⟩⟩
    by_cases e : b' = b
    · exact e ▸ hb
    · exact (b5 b' (by simpa only [update_of_ne e] using hb')).2
  · exact h.seats.ledger i hi id' h' ((update_of_ne e ..).symm.trans hh)
  · subst e; simpa [Ledger.staged, hp] using h.seats.entered i id' q hq
  · simpa only [Ledger.staged, update_of_ne e] using h.seats.entered i id' q hq
  · subst e
    obtain rfl := Option.mem_unique hh (update_self ..)
    obtain ⟨b1, b2⟩ := h.seats.vault i hi id' p hp
    refine ⟨listed ▸ b1, fun b' hb' n => ?_⟩
    by_cases e : b' = b
    · exact e ▸ now n
    · exact drawn _ (b2 b' (by simpa only [update_of_ne e] using hb') n)
  · obtain ⟨b1, b2⟩ := h.seats.vault i hi id' h' ((update_of_ne e ..).symm.trans hh)
    exact ⟨listed ▸ b1, fun b' hb' n => drawn _ (b2 b' hb' n)⟩

end Glaze.Game.Hybrid
