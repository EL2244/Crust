import Ml87.Glaze.Joined.Proof.Pool.SimCommitTools
-- A copy of `Glaze.Joined.Proof.Pool.SimCommit` at the constants of ML-DSA-87.
/-! # Commit and Reveal -/
noncomputable section
namespace Glaze.Game.Joined.Hybrid
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest Matrix
open Finset hiding image
open scoped ENNReal
variable {Γ : Setting} {ν : PMF (Option Trial)} {C : Finset (Party Γ.ρ)} {Qa Qs : ℕ} {k : Public} {s : Left Γ ν} {t : Right Γ ν}
/-- The relation while party `i` runs an operation on both sides. -/
abbrev Sides (C : Finset (Party Γ.ρ)) (k : Public) (s : Left Γ ν) (t : Right Γ ν) (b : Below Γ) (u : Under Γ) : Prop :=
  Rel C k (s.1, b) (t.1, { t.cfg with shared := u.1 }, u.2)
theorem Sides.ora {b u} (h : Sides C k s t b u) (i sent z) : Coupled (fun r r' => r.1 = r'.1 ∧ Sides C k s t r.2 r'.2 ∧ r.2.2.2.2.2.2 = b.2.2.2.2.2) 1 0
    (callL ν C Qa i sent (.inl (.inr z)) b) (callG i (.inl (.inr z)) u) := by
  rw [callL, top_ora, callG_oracle, show u.2 (.inr z) = _ from h.tables.ora z]
  exact coupled_maps _ fun v _ => ⟨rfl, Rel.ora h z v, rfl⟩
theorem top_spin {i id p b} (hi : i ∉ C) (sent) {β : Below Γ} (hp : β.2.1.seats i id = some p) (five : p.step = 5)
    (tag : β.2.2.2.2.2.tossed p.seed = some id) (order : β.2.2.2.2.2.order id = p.order) (hb : b < p.order.blocks) :
    topHost ν C Qa (.inl (.ask i sent (.spin id b))) β = (peek (β.2.2.2.2.2.spins (id, b)) (spun _ Γ.R p.order.K)).map fun ω =>
      (some fun _ => ((ω i).1, padWith 0 fun n : Fin p.order.K => (ω i).2 n), β.setSpins (update β.2.2.2.2.2.spins (id, b) (some ω))) := by
  simp only [top_ask C Qa hi, asking, Ask.pool, hp, five, if_true, lawWith_seq]
  rw [lower_turn C i tag (order ▸ hb), order, PMF.bind_map, PMF.map_bind]
  refine congrArg _ (funext fun ω => ?_)
  simp only [Function.comp]
  rw [lawWith_each_pure (v := fun n => (ω i).2 n) fun n => ?_, PMF.pure_bind, lawWith_pure, PMF.pure_map]
  rw [lower_shifts C i (id := id) (by exact tag) (by rw [show TossSt.order _ id = _ from order]; exact num_lt _ hb n.2)]
  simp only [order, num_div _ n.2, num_mod _ n.2, update_self, update_idem, peek, Option.elim_some, PMF.pure_map]
theorem Sides.spin {β u} (h : Sides C k s t β u) {i id p b} (sent) (hi : i ∉ C) (hp : (s.ledger i).pools id = some p) (tag : p.tag ≠ none)
    (hb : b < p.order.blocks) : Coupled (fun r r' => (∃ ω, r.1 = some (fun _ => ((ω i).1, padWith 0 fun n : Fin p.order.K => (ω i).2 n)) ∧ r'.1 = some ω) ∧
        Sides C k s t r.2 r'.2 ∧ r.2.2.2.2.2.2.spins (id, b) ≠ none) 1 0
      (callL ν C Qa i sent (.inr (.spin id b)) β) (callG i (.inr (.spin id b)) u) := by
  obtain ⟨p', c, L, w, q, τ, l, a, -, order, -⟩ := h.live_of hi hp tag
  rw [order] at hb ⊢
  rw [callL, top_spin hi sent a.seat a.five a.ready.tossed a.ready.sized hb, callG_ask, check_spin _ a.pool (by simp [a.tossed]) (a.order ▸ hb), PMF.map_comp,
    a.pooled.spins, a.order]
  exact coupled_maps _ fun ω _ => ⟨⟨ω, rfl, rfl⟩, a.order ▸ Rel.spin h a.pool (by simp [a.ready.list]) ω, by simp⟩
theorem commit_follows (h : Rel C k s t) {i id p b} (sent) (hi : i ∉ C) (hp : (s.ledger i).pools id = some p) (tag : p.tag ≠ none)
    (hb : b < p.order.blocks) (π) : Coupled (fun r r' => r.1.1 = r'.1.1 ∧ r'.1.2 = { r.1.2 with pair := π } ∧
        r.1.2.listed = (s.vault i).listed ∧ (∀ z, (s.vault i).drawn z ≠ none → r.1.2.drawn z ≠ none) ∧
        (∀ n : Fin p.order.K, r.1.2.drawn (id, p.order.number b n) ≠ none) ∧ Sides C k s t r.2 r'.2 ∧ r.2.2.2.2.2.2.spins (id, b) ≠ none) 1 0
      (lawWith (callL ν C Qa i sent) (operate k i (.commit id p.set p.order b) (s.vault i)) s.2)
      (lawWith (callG i) (operate k i (.commit id p.set p.order b) { s.vault i with pair := π }) (t.cfg.shared, t.table)) := by
  simp only [operate, lawWith_sample_seq, Joined.ora, Joined.ask, lawWith_call_seq]
  refine Coupled.bind' (Coupled.refl _) ?_
  rintro sd _ rfl
  refine Coupled.bind' (Sides.ora (b := s.2) (u := (t.cfg.shared, t.table)) h i sent _) ?_
  rintro ⟨cm, b₁⟩ ⟨_, u₁⟩ ⟨rfl, h₁, -⟩
  refine Coupled.bind' (h₁.spin sent hi hp tag hb) ?_
  rintro ⟨_, b₂⟩ ⟨_, u₂⟩ ⟨⟨ω, rfl, rfl⟩, h₂⟩
  rw [lawWith_seq, lawWith_seq]
  refine Coupled.bind' (coupled_each_with (P := fun x => x.1 ≠ none) (Inv := fun β u => Sides C k s t β u ∧ β.2.2.2.2.2.spins (id, b) ≠ none)
    (fun n b₃ u₃ h₃ => ?_) h₂) ?_
  · obtain ⟨-, -, -, -, -, -, -, listed, -⟩ := h.seats.ledger i hi id p hp
    obtain ⟨e, he⟩ := Option.ne_none_iff_exists'.1 (listed _ (num_lt _ hb n.2))
    simp only [he, lawWith_sample_seq, lawWith_call_seq, Spin.at, padWith_fin]
    refine Coupled.bind' (Coupled.refl _) ?_
    rintro d _ rfl
    refine Coupled.bind' (h₃.1.ora i sent _) ?_
    rintro ⟨x, b₄⟩ ⟨_, u₄⟩ ⟨rfl, h₄, e₄⟩
    exact Coupled.pure ⟨rfl, by simp, h₄, e₄ ▸ h₃.2⟩
  · rintro ⟨r, b₃⟩ ⟨_, u₃⟩ ⟨rfl, hr, h₃⟩
    refine Coupled.pure ⟨rfl, rfl, rfl, fun z hz => ?_, fun n => ?_, h₃⟩
    · dsimp only; split_ifs
      exacts [hr _, hz]
    · dsimp only; rw [dif_pos ⟨n, rfl⟩]; exact hr _
theorem follows_commit (i run id b) : Follows ν C Qa Qs k (.step i run (.inr (.commit id b))) := by
  refine follows_within (y := .inr (.commit id b)) (g := fun y _ => .inner y) (f := fun r => .inner r.1) (by simp) (by simp)
    (fun o b => lawWith_map ..) (fun _ => rfl) (fun _ => rfl) (fun _ _ _ _ => rfl) fun s t h hi => ?_
  simp only [control]
  rcases hp : (s.ledger i).pools id with _ | p
  · exact Coupled.pure (h.done hi _)
  dsimp only
  split_ifs with c
  swap
  · exact Coupled.pure (h.done hi _)
  obtain ⟨tag, hb, fresh⟩ := c
  obtain ⟨⟨_, _, _, st₁⟩, hp₁, rfl, rfl, rfl, stage⟩ := h.parties.held₁ hi hp
  have fresh₁ : st₁ b = .fresh := (fresh ▸ stage b : Stages .fresh _).eq nofun
  obtain ⟨key, vault⟩ := h.parties.key i hi
  simp only [op, lawWith_call_seq, opR_eq, relay, lawWith_map]
  rw [opL_eq _ _ _ _ _ _ (by simp), law_stepping _ _ (fun e => hi ((h.logs.corrupt i).1.1 e)) (by trivial)]
  simp only [control, show (t.2.1.state i).2.1.pools id = _ from hp₁, tag, hb, fresh₁, ne_eq, not_false_eq_true,
    and_self, if_true, op, lawWith_call_seq, opG_eq, show (t.2.1.state i).1 = _ from key, show (t.2.1.state i).2.2 = _ from vault,
    PMF.bind_map, PMF.map_bind, PMF.bind_bind, lawWith_pure, PMF.pure_map, PMF.pure_bind, Function.comp_def]
  refine Coupled.bind' (commit_follows h _ hi hp tag hb _) fun r r' ⟨e₁, e₂, e₃, e₄, e₅, h₁, e₆⟩ => Coupled.pure ?_
  rw [← e₁]
  exact done_staged h₁ (update_eq_self ..).symm hi hp hp₁ (.inl rfl) (by rw [e₂, vault]) e₃ e₄ ⟨tag, hb, e₆, e₅, by rintro _ _ _ ⟨⟩, by rintro _ _ _ _ _ ⟨⟩⟩ rfl rfl

/-! ## Reveal -/
theorem follows_reveal (i run id b e) : Follows ν C Qa Qs k (.step i run (.inr (.reveal id b e))) := by
  refine follows_within (y := .inr (.reveal id b e)) (g := fun y _ => .inner y) (f := fun r => .inner r.1) (by simp) (by simp)
    (fun o b => lawWith_map ..) (fun _ => rfl) (fun _ => rfl) (fun _ _ _ _ => rfl) fun s t h hi => ?_
  rcases hp : (s.ledger i).pools id with _ | p
  · simp only [control, hp]; exact Coupled.pure (h.done hi _)
  rcases hM : (s.ledger i).approved run with _ | M
  · simp only [control, hp, hM]; exact Coupled.pure (h.done hi _)
  by_cases c : p.stage b = .committed
  swap
  · simp only [control, hp, hM, if_neg c]; exact Coupled.pure (h.done hi _)
  obtain ⟨⟨_, _, _, st₁⟩, hp₁, rfl, rfl, rfl, stage⟩ := h.parties.held₁ hi hp
  have c₁ : st₁ b = .committed := (c ▸ stage b : Stages .committed _).eq nofun
  obtain ⟨key, vault⟩ := h.parties.key i hi
  rw [control_reveal k i run e hp hM c]
  refine h.reads (sure_binding ..) fun r T h₁ fix => ?_
  simp only [op, lawWith_call, opR_eq, relay, lawWith_map]
  rw [opL_eq _ _ _ _ _ _ (by simp), law_stepping _ _ (g := (t.cfg, T)) (fun e => hi ((h.logs.corrupt i).1.1 e)) (by trivial), key,
    control_reveal k i run e hp₁ ((congrFun (h.parties.approved i hi) run).trans hM) c₁, lawWith_seq, fix.party]
  simp only [op, lawWith_call, lawWith_map, opG_eq, operate, lawWith_pure, PMF.pure_map, PMF.pure_bind]
  refine Coupled.pure ?_
  rw [show (t.cfg.state i).2.2.seed = (s.vault i).seed by rw [vault]]
  exact done_staged (z := t.stand) (sh := t.cfg.shared) h₁ (update_eq_self ..).symm hi hp hp₁ (.inl rfl) (by rw [vault]) rfl (fun _ e => e)
    (h₁.seats.begun hi hp (by simp [c])).plain rfl rfl
theorem onCommit : OnCommit := fun _ _ _ _ _ _ x _ _ hx => by
  dsimp only at hx; split at hx
  exacts [follows_commit _ _ _ _, follows_reveal _ _ _ _ _, by cases hx]

end Glaze.Game.Joined.Hybrid
