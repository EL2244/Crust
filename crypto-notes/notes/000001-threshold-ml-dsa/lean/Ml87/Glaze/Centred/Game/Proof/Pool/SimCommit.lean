import Ml87.Glaze.Centred.Game.Proof.Pool.SimCommitTools
-- A copy of `Glaze.Centred.Game.Proof.Pool.SimCommit` at the constants of ML-DSA-87.
/-! # Commit and Reveal -/
noncomputable section
namespace Glaze.Game.Hybrid
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
open scoped ENNReal
section
variable {Q Q' α σ τ : Type} {R : Q → Type} {R' : Q' → Type} {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q') → τ → PMF (R' x × τ)}
/-- Two loops whose passes give equal values with a property, and keep a relation. -/
theorem coupled_each_with {n : ℕ} {Inv : σ → τ → Prop} {P : α → Prop} {f : Fin n → Prog Q R α} {f' : Fin n → Prog Q' R' α}
    (step : ∀ j s t, Inv s t → Coupled (fun r r' => r.1 = r'.1 ∧ P r.1 ∧ Inv r.2 r'.2) 1 0 (lawWith h (f j) s) (lawWith h' (f' j) t))
    {s : σ} {t : τ} (hs : Inv s t) :
    Coupled (fun r r' => r.1 = r'.1 ∧ (∀ j, P (r.1 j)) ∧ Inv r.2 r'.2) 1 0 (lawWith h (each n f) s) (lawWith h' (each n f') t) := by
  induction n generalizing s t with
  | zero => exact Coupled.pure ⟨rfl, fun j => j.elim0, hs⟩
  | succ n ih =>
    rw [each_succ, each_succ, lawWith_seq, lawWith_seq]
    refine Coupled.bind' (step 0 s t hs) fun r r' e => ?_
    rw [lawWith_seq, lawWith_seq]
    exact Coupled.bind' (ih (fun j => step j.succ) e.2.2) fun y y' e' =>
      Coupled.pure ⟨by rw [e.1, e'.1], Fin.cases e.2.1 e'.2.1, e'.2.2⟩
end
variable {Γ : Setting} {C : Finset (Party Γ.ρ)} {Qa Qs Qr : ℕ} {k : Public} {s : Left Γ} {t : Right Γ}
/-- The relation while party `i` runs an operation on both sides. -/
abbrev Sides (C : Finset (Party Γ.ρ)) (k : Public) (s : Left Γ) (t : Right Γ) (b : Below Γ) (u : Under Γ) : Prop :=
  Rel C k (s.1, b) (t.1, { t.cfg with shared := u.1 }, u.2)
theorem Sides.ora {b u} (h : Sides C k s t b u) (i sent z) : Coupled (fun r r' => r.1 = r'.1 ∧ Sides C k s t r.2 r'.2) 1 0
    (callL C Qa Qr i sent (.inl (.inr z)) b) (callG i (.inl (.inr z)) u) := by
  rw [callL, top_ora, callG_oracle, show u.2 (.inr z) = _ from h.tables.ora z]
  exact coupled_maps _ fun v _ => ⟨rfl, Rel.ora h z v⟩
theorem Sides.twist {b u} (h : Sides C k s t b u) {i id p n} (sent) (hi : i ∉ C) (hp : (s.ledger i).pools id = some p) (tag : p.tag ≠ none)
    (hn : n < p.order.size) : Coupled (fun r r' => (∃ ω, r.1 = some (fun _ => ω i) ∧ r'.1 = some ω) ∧ Sides C k s t r.2 r'.2) 1 0
      (callL C Qa Qr i sent (.inr (.twist id n)) b) (callG i (.inr (.twist id n)) u) := by
  obtain ⟨p', hp', seven, -, size⟩ := h.seats.seat_of hi hp tag
  obtain ⟨c, L, r⟩ := h.seats.readyOf hp' seven
  obtain ⟨q, hq, -, size', tag', -, tw, -⟩ := h.pool_of hp' seven r
  have hn' : n < b.2.2.2.2.2.size id := hn.trans_eq ((congrArg Order.size size).trans (show _ = p'.size from r.sized).symm)
  rw [callL, top_twist C Qa Qr hi sent hp' seven r.tossed hn', callG_ask, check_twist _ hq (by simp [tag']) (by rwa [size', ← size]), PMF.map_comp,
    tw]
  exact coupled_maps _ fun ω _ => ⟨⟨ω, rfl, rfl⟩, Rel.twist h hq (by simp [r.list]) hn' ω⟩
theorem commit_follows (h : Rel C k s t) {i id p b} (sent) (hi : i ∉ C) (hp : (s.ledger i).pools id = some p) (tag : p.tag ≠ none)
    (hb : b < p.order.blocks) (π) : Coupled (fun r r' => r.1.1 = r'.1.1 ∧ r'.1.2 = { r.1.2 with pair := π } ∧
        r.1.2.listed = (s.vault i).listed ∧ (∀ z, (s.vault i).drawn z ≠ none → r.1.2.drawn z ≠ none) ∧
        (∀ n : Fin p.order.K, r.1.2.drawn (id, p.order.number b n) ≠ none) ∧ Sides C k s t r.2 r'.2) 1 0
      (lawWith (callL C Qa Qr i sent) (operate k i (.commit id p.set p.order b) (s.vault i)) s.2)
      (lawWith (callG i) (operate k i (.commit id p.set p.order b) { s.vault i with pair := π }) (t.cfg.shared, t.table)) := by
  simp only [operate, lawWith_sample_seq, Game.ora, lawWith_call_seq]
  refine Coupled.bind' (Coupled.refl _) ?_
  rintro sd _ rfl
  refine Coupled.bind' (Sides.ora (b := s.2) (u := (t.cfg.shared, t.table)) h i sent _) ?_
  rintro ⟨cm, b₁⟩ ⟨_, u₁⟩ ⟨rfl, h₁⟩
  rw [lawWith_seq, lawWith_seq]
  refine Coupled.bind' (coupled_each_with (P := fun x => x.1 ≠ none) (Inv := Sides C k s t) (fun n b₂ u₂ h₂ => ?_) h₁) ?_
  · obtain ⟨e, he⟩ := Option.ne_none_iff_exists'.1 ((h.seats.vault i hi id p hp).1 _ (Order.number_lt _ hb n.2))
    simp only [Game.ask, lawWith_call_seq, he]
    refine Coupled.bind' (h₂.twist sent hi hp tag (Order.number_lt _ hb n.2)) ?_
    rintro ⟨_, b₃⟩ ⟨_, u₃⟩ ⟨⟨ω, rfl, rfl⟩, h₃⟩
    simp only [lawWith_sample_seq, lawWith_call_seq]
    refine Coupled.bind' (Coupled.refl _) ?_
    rintro d _ rfl
    refine Coupled.bind' (h₃.ora i sent _) ?_
    rintro ⟨x, b₄⟩ ⟨_, u₄⟩ ⟨rfl, h₄⟩
    exact Coupled.pure ⟨rfl, by simp, h₄⟩
  · rintro ⟨r, b₂⟩ ⟨_, u₂⟩ ⟨rfl, hr, h₂⟩
    refine Coupled.pure ⟨rfl, rfl, rfl, fun z hz => ?_, fun n => ?_, h₂⟩
    · dsimp only; split_ifs
      exacts [hr _, hz]
    · dsimp only; rw [dif_pos ⟨n, rfl⟩]; exact hr _
theorem follows_commit (i run id b) : Follows C Qa Qs Qr k (.step i run (.inr (.commit id b))) := by
  refine follows_within (y := .inr (.commit id b)) (g := fun y _ => .inner y) (f := fun _ y => .inner y) (by simp)
    (fun o b => lawWith_map ..) (fun _ => rfl) (fun _ => rfl) fun s t h hi => ?_
  simp only [and_true, control]
  rcases hp : (s.ledger i).pools id with _ | p
  · exact Coupled.pure (h.done hi _)
  dsimp only
  split_ifs with c
  swap
  · exact Coupled.pure (h.done hi _)
  obtain ⟨tag, hb, fresh⟩ := c
  obtain ⟨⟨_, _, _, st₁⟩, hp₁, rfl, rfl, rfl, stage⟩ := h.parties.held₁ hi hp
  have fresh₁ : st₁ b = .fresh := by simpa only [fresh, Stages] using stage b
  obtain ⟨key, vault⟩ := h.parties.key i hi
  simp only [op, lawWith_call_seq, opR_eq, relay, lawWith_map]
  rw [opL_eq _ _ _ _ _ _ (by simp), law_stepping _ _ (fun e => hi ((h.logs.corrupt i).1.1 e)) (by trivial)]
  simp only [control, show (t.2.1.state i).2.1.pools id = _ from hp₁, tag, hb, fresh₁, ne_eq, not_false_eq_true,
    and_self, if_true, op, lawWith_call_seq, opG_eq, show (t.2.1.state i).1 = _ from key, show (t.2.1.state i).2.2 = _ from vault,
    PMF.bind_map, PMF.map_bind, PMF.bind_bind, lawWith_pure, PMF.pure_map, PMF.pure_bind, Function.comp_def, Order.read_read]
  refine Coupled.bind' (commit_follows h _ hi hp tag hb _) fun r r' ⟨e₁, e₂, e₃, e₄, e₅, h₁⟩ => Coupled.pure ?_
  rw [← e₁]
  exact done_staged h₁ hi hp hp₁ tag hb (by exact rfl) (by rw [e₂, vault]) e₃ e₄ e₅ rfl rfl

/-! ## Reveal -/
section
variable {α β : Type} {Post : α × Vault Γ × Below Γ → β × (Rounds Γ × Stand Γ) × Game₁ Γ → Prop} {σ τ b cfg T i run pair sent x v a}
  (h : Rel C k (σ, b) (τ, cfg, T))
include h
theorem read_hash (y) {f : Out → Code Γ α} {f' : Out → Code Γ β} (c : ∀ o b' T', Rel C k (σ, b') (τ, cfg, T') → Grows T T' →
      T' (.inl y) = some o → Coupled Post 1 0 (lawWith (opL C Qa Qr k i sent) (f o) (v, b'))
        (lawWith (opR C Qa Qs i run pair sent x) (f' o) (a, cfg, T'))) :
    Coupled Post 1 0 (lawWith (opL C Qa Qr k i sent) (op (.hash y) >>= f) (v, b))
      (lawWith (opR C Qa Qs i run pair sent x) (op (.hash y) >>= f') (a, cfg, T)) := by
  simp only [op, lawWith_call_seq, opR_eq, relay]
  rw [opL_eq _ _ _ _ _ _ (by simp)]
  simp only [operate, move, lawWith_map, lawWith_call, callL, top_hash, check_oracle, env_eq, PMF.map_comp, PMF.bind_map]
  rw [← show T (.inl y) = b.1 y from h.tables.hash y]
  refine Coupled.bind' (coupled_support (Coupled.refl _) (Rel' := fun o o' => o ∈ _ ∧ o = o') fun o ho o' e => ⟨ho, e⟩) ?_
  rintro o _ ⟨ho, rfl⟩
  exact c o _ _ (h.hash fun w hw => peek_eq ho w ((h.tables.hash y).trans hw)) (by dsimp only; convert Grows.put (mem_peek ho)) (update_self ..)
theorem read_ora (z) {f : z.Ans → Code Γ α} {f' : z.Ans → Code Γ β} (c : ∀ o b' T', Rel C k (σ, b') (τ, cfg, T') → Grows T T' →
      T' (.inr z) = some o → Coupled Post 1 0 (lawWith (opL C Qa Qr k i sent) (f o) (v, b'))
        (lawWith (opR C Qa Qs i run pair sent x) (f' o) (a, cfg, T'))) :
    Coupled Post 1 0 (lawWith (opL C Qa Qr k i sent) (op (.ora z) >>= f) (v, b))
      (lawWith (opR C Qa Qs i run pair sent x) (op (.ora z) >>= f') (a, cfg, T)) := by
  simp only [op, lawWith_call_seq, opR_eq, relay]
  rw [opL_eq _ _ _ _ _ _ (by simp)]
  simp only [operate, Game.ora, move, lawWith_map, lawWith_call, callL, top_ora, check_oracle, env_eq, PMF.map_comp, PMF.bind_map]
  rw [← show T (.inr z) = b.2.2.2.1.ora z from h.tables.ora z]
  refine Coupled.bind' (coupled_support (Coupled.refl _) (Rel' := fun o o' => o ∈ _ ∧ o = o') fun o ho o' e => ⟨ho, e⟩) ?_
  rintro o _ ⟨ho, rfl⟩
  exact c o _ _ (h.ora z o) (by dsimp only; convert Grows.put (mem_peek ho)) (update_self ..)
end
/-- A read that was made before gives the same value and changes nothing. -/
theorem again_hash {i y o v} {u : Under Γ} (e : u.2 (.inl y) = some o) : opG k i (.hash y) (v, u) = .pure (o, v, u) := by
  simp only [opG_eq, operate, lawWith_map, lawWith_call, callG_oracle, e, peek, Option.elim_some, PMF.pure_map]
  rw [← e, update_eq_self]
theorem again_ora {i z o v} {u : Under Γ} (e : u.2 (.inr z) = some o) : opG k i (.ora z) (v, u) = .pure (o, v, u) := by
  simp only [opG_eq, operate, Game.ora, lawWith_map, lawWith_call, callG_oracle, e, peek, Option.elim_some, PMF.pure_map]
  rw [← e, update_eq_self]
theorem follows_reveal (i run id b cms sums) : Follows C Qa Qs Qr k (.step i run (.inr (.reveal id b cms sums))) := by
  refine follows_within (y := .inr (.reveal id b cms sums)) (g := fun y _ => .inner y) (f := fun _ y => .inner y) (by simp)
    (fun o b => lawWith_map ..) (fun _ => rfl) (fun _ => rfl) fun s t h hi => ?_
  simp only [and_true, control]
  rcases hp : (s.ledger i).pools id with _ | p
  · exact Coupled.pure (h.done hi _)
  rcases hM : (s.ledger i).approved run with _ | M
  · exact Coupled.pure (h.done hi _)
  dsimp only
  split_ifs with c
  swap
  · exact Coupled.pure (h.done hi _)
  obtain ⟨⟨_, _, _, st₁⟩, hp₁, rfl, rfl, rfl, stage⟩ := h.parties.held₁ hi hp
  have c₁ : st₁ b = .committed (cms i) := by simpa only [c, Stages] using stage b
  obtain ⟨key, vault⟩ := h.parties.key i hi
  obtain ⟨-, -, -, -, -, -, used⟩ := h.seats.ledger i hi id p hp
  obtain ⟨tag, hb⟩ := used b (by simp [c])
  simp only [digest, bind_assoc, pure_bind]
  refine read_hash (σ := s.1) (τ := t.1) (cfg := t.cfg) h _ fun o₁ b₁ T₁ h₁ _ e₁ => read_hash h₁ _ fun o₂ b₂ T₂ h₂ g₂ e₂ =>
    read_ora h₂ _ fun ct b₃ T₃ h₃ g₃ e₃ => ?_
  simp only [op, lawWith_call_seq, opR_eq, relay, lawWith_map]
  rw [opL_eq _ _ _ _ _ _ (by simp), law_stepping _ _ (g := (t.cfg, T₃)) (fun e => hi ((h.logs.corrupt i).1.1 e)) (by trivial), key]
  simp only [control, hp₁, h.parties.approved i hi, hM, c₁, if_true]
  rw [Order.read_read]
  simp only [digest, bind_assoc, pure_bind, op, lawWith_call_seq,
    again_hash (u := (t.cfg.shared, T₃)) (g₃ _ _ (g₂ _ _ e₁)), again_hash (u := (t.cfg.shared, T₃)) (g₃ _ _ e₂),
    again_ora (u := (t.cfg.shared, T₃)) e₃, PMF.pure_bind]
  simp only [opG_eq, operate, lawWith_pure, PMF.pure_map, PMF.pure_bind]
  refine Coupled.pure ?_
  rw [show (t.cfg.state i).2.2.seed = (s.vault i).seed by rw [vault]]
  exact done_staged (z := t.stand) (sh := t.cfg.shared) h₃ hi hp hp₁ tag hb (by exact rfl) (by rw [vault]) rfl (fun _ e => e)
    ((h.seats.vault i hi id p hp).2 b (by simp [c])) rfl rfl
theorem onCommit : OnCommit := fun _ _ _ _ _ _ x _ _ hx => by
  dsimp only at hx; split at hx
  exacts [follows_commit _ _ _ _, follows_reveal _ _ _ _ _ _, by cases hx]

end Glaze.Game.Hybrid
