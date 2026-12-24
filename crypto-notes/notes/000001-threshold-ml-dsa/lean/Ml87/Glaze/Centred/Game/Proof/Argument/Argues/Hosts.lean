import Ml87.Glaze.Centred.Game.Proof.Argument.Argues.Desk
-- A copy of `Glaze.Centred.Game.Proof.Argument.Argues.Hosts` at the constants of ML-DSA-87.
/-! # The two worlds with the board: hosts, logs and the end of a step -/
noncomputable section
namespace Glaze.Game.Argument.Host
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest Common.Hop
open Finset hiding image
variable {Γ : Setting} (g : Fixed Γ) (C : Finset (Party Γ.ρ)) (cap : ℕ) {α : Type}

/-! ## The environment beside the board -/
def boardHost (x : Ora₃ Γ ⊕ Use Γ) (s : Noted Γ × Desk Γ × Ideal Γ) : PMF (Uses Γ x × Noted Γ × Desk Γ × Ideal Γ) :=
  shut (serving C cap (fun z s => (fun r => (r.1, r.2, s.2)) <$> s.1.pen (reading (ora₃ z))) (boarding C) x s)
theorem board_use {C cap} {x : Use Γ} {n e} (h : Noted.Allows n C cap x) : lawWith (boardHost C cap) (use x) (n, e) =
    (shut (boarding C n x e)).map fun r => (r.1, n.after x, r.2) := by
  simp only [use, lawWith_call, boardHost, serving, if_pos h, shut_map]
variable (i : Party Γ.ρ) (os : Party Γ.ρ → Option Opening)
/-- Coins, opening, simulator and board. -/
abbrev Near (Γ : Setting) := (Ideal Γ × Option Opening) × Desk Γ × Ideal Γ
/-- The calls of a step, where no use is refused. -/
def loose : (x : Ask₂ Γ) → Near Γ → PMF (x.Ans × Near Γ)
  | .take id S B, u => (ideal₂ (· ∈ C) (some i) (.take id S B) u.1.1).map fun r => (r.1, (r.2, u.1.2), u.2)
  | .commit id e, u => (shut (boarding C {} (.commit id i (orderAt u.1.1 id).shape (filled e)) u.2)).map fun r => (r.1, u.1, r.2)
  | .accept r, u => (shut (boarding C {} (.accept r (orderAt u.1.1 r.1).shape) u.2)).map fun r => (r.1, u.1, r.2)
  | .prove r c radius, u => (shut (boarding C {} (.prove r.1 i c radius) u.2)).map fun r => (Option.isSome r.1, (u.1.1, r.1), r.2)
  | .verify r c, u => (os r.2.1).elim (.pure (false, u)) fun o =>
      (shut (boarding C { size := fun id => some (orderAt u.1.1 id).shape } (.verify r c o) u.2)).map fun r => (r.1, u.1, r.2)
  | .make .., u | .bind .., u => .pure ((), u)
theorem loose_call (x : Ask₂ Γ) (G v u) (ready : Ready C cap i x G) (rel : G = (v.1.1, v.2.1) ∧ u = (v.1, v.2.2)) :
    Tied (fun r r' => r.1 = r'.1 ∧ ∃ G', Goes C i x G r.1 G' ∧ G' = (r.2.1.1, r.2.2.1) ∧ r'.2 = (r.2.1, r.2.2.2))
      (under (boardHost C cap) (using' C i os) x v) (loose C i os x u) := by
  obtain ⟨⟨z, o⟩, n, e⟩ := v
  obtain ⟨rfl, rfl⟩ := rel
  cases x with
  | make | bind => simp only [under, using', loose, lawWith_pure, PMF.pure_map]; exact Coupled.pure ⟨trivial, _, rfl, rfl, rfl⟩
  | take id S B =>
    simp only [under, using', loose, lawWith_map, lawWith_sample, PMF.map_comp]
    exact Tied.maps _ fun r hr => ⟨rfl, (r.2, n), ⟨hr, rfl⟩, rfl, rfl⟩
  | commit id f =>
    simp only [under, using', loose, lawWith_map, board_use ready.2, PMF.map_comp]
    exact Tied.maps _ fun r _ => ⟨rfl, _, rfl, rfl, rfl⟩
  | accept r =>
    simp only [under, using', loose, lawWith_map, board_use (x := .accept r _) ready, PMF.map_comp]
    exact Tied.maps _ fun r _ => ⟨trivial, _, rfl, rfl, rfl⟩
  | prove r c radius =>
    simp only [under, using', loose, lawWith_map, board_use (x := .prove r.1 i c radius) ready, PMF.map_comp]
    exact Tied.maps _ fun r _ => ⟨rfl, _, rfl, rfl, rfl⟩
  | verify r c =>
    simp only [under, using', loose]
    rcases os r.2.1 with _ | y
    · simp only [Option.elim_none, lawWith_pure, PMF.pure_map]; exact Coupled.pure ⟨rfl, _, rfl, rfl, rfl⟩
    · obtain ⟨d, b⟩ := e
      have : boarding C n (.verify r c y) (d, b) = boarding C { size := fun id => some (orderAt z id).shape } (.verify r c y) (d, b) := by
        simp only [boarding, show n.size r.1 = _ from ready.2.1]
      simp only [Option.elim_some, lawWith_map, board_use (x := .verify r c y) ready.2.2, this, PMF.map_comp]
      exact Tied.maps _ fun r _ => ⟨rfl, _, rfl, rfl, rfl⟩

/-! ## The game over the board -/
variable (Qa Qs Qr : ℕ)
def game₂ (x : Move (scheme₂ Γ)) (c : Config (scheme₂ Γ)) : PMF (x.Reply × Config (scheme₂ Γ)) := fixed g ((model₂ Γ Qa Qs Qr).answer x c)
/-- Coins and board, as party `i` calls them. -/
def asked (x : Ask₂ Γ) (z : Ideal Γ) : PMF (x.Ans × Ideal Γ) := ideal₂ (· ∈ C) (some i) x z
variable {C} {log : Log (scheme₂ Γ)} (bad : log.Corrupt = (· ∈ C)) (state : Party Γ.ρ → State₂ Γ) (z : Ideal Γ)
def IsOracle : Move (scheme₂ Γ) → Prop | .oracle _ => True | _ => False
theorem law_only {p : OnBoard Γ α} (h : Only IsOracle p) (c) : lawWith (game₂ g Qa Qs Qr) p c = .pure (Hop.eval (asMoves g) p, c) :=
  h.law fun x hx => by cases x <;> first | rfl | exact hx.elim
include bad
theorem law_ideal (c x) : lawWith (game₂ g Qa Qs Qr) (move₂ (.ideal c x)) ⟨log, state, z⟩ = if ∀ l ∈ c, l ∈ C then
    (ideal₂ (· ∈ C) c x z).map fun r => (some r.1, ⟨log, state, r.2⟩) else .pure (none, ⟨log, state, z⟩) := by
  simp only [move₂, lawWith_call, game₂, Model.answer, bad]
  by_cases h : ∀ l ∈ c, l ∈ C
  · simp only [if_pos h, fixed_map, fixed_sample]
  · simp only [if_neg h]; rfl
theorem law_move (run x) : lawWith (game₂ g Qa Qs Qr) (move₂ (.step i run x)) ⟨log, state, z⟩ =
    if i ∉ C ∧ (model₂ Γ Qa Qs Qr).allows log i run x ∧ (x.isLeft → ∀ t, ¬ log.Started i run t) then
      (lawWith (asked C i) (stepAt g i run x (state i)) z).map fun r =>
        (some (r.1.1, []), ⟨log.add (.step i run x r.1.1 []), update state i r.1.2, r.2⟩)
    else .pure (none, ⟨log, state, z⟩) := by
  simp only [move₂, lawWith_call, game₂, Model.answer, bad]
  split
  swap; · rfl
  rw [fixed_bind, fixed_sample]
  refine (PMF.pure_bind ..).trans ?_
  simp only [serve_map, bind_map_left, bind_pure_comp, fixed_map, Host.fixed_serve, stepAt, lawWith_via, fixed_pure]
  refine (PMF.map_comp ..).trans ?_
  congr 2
  · funext r; simp only [Function.comp]; congr!
  · funext y z; rcases y with y | y
    · rfl
    · exact (fixed_sample ..).trans (lawWith_call (asked C i) y z).symm
omit bad

/-! ## Logs -/
/-- Two logs on which the caps give one verdict. -/
structure Caps (w w' : Log (scheme₂ Γ)) : Prop where
  length : (joins₂ w).length = (joins₂ w').length
  joins : ∀ p : B32 × Order Γ, p.2.blocks ≠ 0 → (p ∈ joins₂ w ↔ p ∈ joins₂ w')
  answers : answers₂ w = answers₂ w'
/-- Two inputs that the caps count in one way. -/
def Like (x x' : In₂ Γ) : Prop :=
  x' = x ∨ (∃ id b r r', x = .answer id b r ∧ x' = .answer id b r') ∨ ∃ id S B, B.blocks = 0 ∧ x = .pool1 id S B ∧ x' = .pool1 0 ∅ 0
variable {i Qa Qs Qr} {w w' : Log (scheme₂ Γ)} {run : ℕ}
theorem Caps.sum (h : Caps w w') (a a' : B32 × Order Γ) (e : a = a' ∨ a.2.blocks = 0 ∧ a'.2.blocks = 0) :
    ∑ p ∈ insert a (joins₂ w).toFinset, p.2.size = ∑ p ∈ insert a' (joins₂ w').toFinset, p.2.size := by
  have f (s : Finset (B32 × Order Γ)) : ∑ p ∈ s, p.2.size = ∑ p ∈ s with p.2.blocks ≠ 0, p.2.size :=
    (sum_filter_of_ne fun p _ n (e : p.2.blocks = 0) => n (by simp [Order.size, e])).symm
  rw [f, f (insert a' _)]; congr 1; ext p
  simp only [mem_filter, mem_insert, List.mem_toFinset, and_congr_left_iff]
  intro n; rw [h.joins p n]
  obtain rfl | e := e
  · rfl
  · exact or_congr_left ⟨fun m => (n (m ▸ e.1)).elim, fun m => (n (m ▸ e.2)).elim⟩
theorem Caps.allows (h : Caps w w') {x x'} (e : Like x x') :
    (model₂ Γ Qa Qs Qr).allows w i run (.inr x) ↔ (model₂ Γ Qa Qs Qr).allows w' i run (.inr x') := by
  have join (id S B id' S' B') (e) : (model₂ Γ Qa Qs Qr).allows w i run (.inr (.pool1 id S B)) ↔
      (model₂ Γ Qa Qs Qr).allows w' i run (.inr (.pool1 id' S' B')) :=
    and_congr (iff_of_eq (congrArg (· ≤ Qa) (h.sum (id, B) (id', B') e))) (iff_of_eq (congrArg (· < Qr) h.length))
  have answer (id b r r') : (model₂ Γ Qa Qs Qr).allows w i run (.inr (.answer id b r)) ↔
      (model₂ Γ Qa Qs Qr).allows w' i run (.inr (.answer id b r')) := by
    show #(insert _ (answers₂ w).toFinset) ≤ _ ↔ #(insert _ (answers₂ w').toFinset) ≤ _
    rw [h.answers]
  obtain rfl | ⟨id, b, r, r', rfl, rfl⟩ | ⟨id, S, B, z, rfl, rfl⟩ := e
  · cases x' <;> first | exact join _ _ _ _ _ _ (.inl rfl) | exact answer .. | rfl
  · exact answer ..
  · exact join _ _ _ _ _ _ (.inr ⟨z, rfl⟩)
theorem Caps.add (h : Caps w w') {x x'} (e : Like x x') (y n) : Caps (w.add (.step i run (.inr x) y n)) (w'.add (.step i run (.inr x') y n)) := by
  have answer (id b r r') : Caps (w.add (.step i run (.inr (.answer id b r)) y n)) (w'.add (.step i run (.inr (.answer id b r')) y n)) := by
    refine ⟨h.length, h.joins, ?_⟩
    have := h.answers
    simp only [answers₂, Log.add, List.filterMap_cons] at this ⊢
    rw [this]; rcases y with y | _ <;> try rfl
    cases y <;> rfl
  obtain rfl | ⟨id, b, r, r', rfl, rfl⟩ | ⟨id, S, B, z, rfl, rfl⟩ := e
  · cases x' <;> first
      | exact answer .. | exact ⟨h.length, h.joins, h.answers⟩
      | exact ⟨congrArg (· + 1) h.length, fun p n => List.mem_cons.trans ((or_congr_right (h.joins p n)).trans List.mem_cons.symm), h.answers⟩
  · exact answer ..
  · exact ⟨congrArg (· + 1) h.length, fun p n => List.mem_cons.trans (Iff.trans (by
      rw [or_iff_right fun e => n (by rw [e]; exact z), or_iff_right fun e => n (by rw [e]; rfl)]; exact h.joins p n) List.mem_cons.symm), h.answers⟩
/-- The log of the environment, the log that the reduction keeps, and the log of the game over the board. -/
structure Logs (C : Finset (Party Γ.ρ)) (w₃ : Log (scheme₃ Γ)) (w w₂ : Log (scheme₂ Γ)) : Prop where
  pub : w₂.pub = w₃.pub
  corrupt : w₂.Corrupt = (· ∈ C)
  started : ∀ i run t, w₂.Started i run t ↔ w₃.Started i run t
  noted : ∀ i run y, ¬ w₂.Noted i run y ∧ ¬ w₃.Noted i run y
  kept : Caps (plainLog w₃) w
  caps : Caps (plainLog w₃) w₂
variable {w₃ : Log (scheme₃ Γ)} {w₂ : Log (scheme₂ Γ)}
theorem Logs.step (h : Logs C w₃ w w₂) {x x'} (e : Like x x') (os y o) : Logs C (w₃.add (.step i run (.inr (x, os)) (y, o) []))
    (w.add (.step i run (.inr x') y [])) (w₂.add (.step i run (.inr x') y [])) := by
  refine ⟨h.pub, ?_, fun l r t => ?_, fun l r t => ?_, h.kept.add e y [], h.caps.add e y []⟩
  · rw [← h.corrupt]; funext l; simp [Log.Corrupt, Log.add]
  · simpa [Log.Started, Log.add] using h.started l r t
  · have := h.noted l r t
    simp only [Log.Noted, Log.add, List.mem_cons, not_exists, not_and] at this ⊢
    exact ⟨fun x o n m => m.elim (fun e => by cases e; simp) (this.1 x o n), fun x o n m => m.elim (fun e => by cases e; simp) (this.2 x o n)⟩
theorem Logs.command (h : Logs C w₃ w w₂) (t y o) : Logs C (w₃.add (.step i run (.inl t) (y, o) [])) w (w₂.add (.step i run (.inl t) y [])) := by
  refine ⟨h.pub, ?_, fun l r t => ?_, fun l r t => ?_, ⟨h.kept.length, h.kept.joins, h.kept.answers⟩,
    ⟨h.caps.length, h.caps.joins, h.caps.answers⟩⟩
  · rw [← h.corrupt]; funext l; simp [Log.Corrupt, Log.add]
  · have := h.started l r t
    simp only [Log.Started, Log.add, List.mem_cons, exists_or] at this ⊢
    exact or_congr (by simp) this
  · have := h.noted l r t
    simp only [Log.Noted, Log.add, List.mem_cons, not_exists, not_and] at this ⊢
    exact ⟨fun x o n m => m.elim (fun e => by cases e; simp) (this.1 x o n), fun x o n m => m.elim (fun e => by cases e; simp) (this.2 x o n)⟩

end Glaze.Game.Argument.Host
