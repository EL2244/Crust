import Ml87.Glaze.Groups.Proof.Argument.Argues.Desk
-- A copy of `Ml87.Glaze.Joined.Proof.Argument.Argues.Hosts` for keys on small groups.
/-! # The two worlds with the board: hosts and logs -/
noncomputable section
namespace Glaze.Game.Joined.Arguing
open Common hiding Vec
open Common.KeyOnly hiding Only
open Common.Threshold Function Classical JointTest Common.Hop Glaze.Game.Argument.Host Matrix
open Finset hiding image
variable {Γ : Setting} {S : Session Γ} (g : Fixed Γ) (C : Finset (Party Γ.ρ)) (cap : ℕ) {α : Type}

/-! ## The environment beside the board -/
def boardHost (x : Ora₃ Γ ⊕ Use Γ) (s : Noted Γ × Desk Γ × Board Γ) : PMF (Uses Γ x × Noted Γ × Desk Γ × Board Γ) :=
  shut (serving C cap (fun z s => (fun r => (r.1, r.2, s.2)) <$> s.1.pen (reading (ora₃ z))) (boarding C) x s)
theorem board_use {C cap} {x : Use Γ} {n e} (h : Noted.Allows n C cap x) : lawWith (boardHost C cap) (use x) (n, e) =
    (shut (boarding C n x e)).map fun r => (r.1, n.after x, r.2) := by
  simp only [use, lawWith_call, boardHost, serving, if_pos h, shut_map]
variable (i : Party Γ.ρ) (os : Party Γ.ρ → Option Evidence)
/-- Session, notes, proof, simulator and board. -/
abbrev Near (S : Session Γ) := Mid S × Desk Γ × Board Γ
/-- The calls of a step, where no use is refused. -/
def loose : (x : Ask₂ Γ) → Near S → PMF (x.Ans × Near S)
  | .inl x, u => (S.own (· ∈ C) i x u.1.1).map fun r => (r.1, (r.2, (sized u.1.2.1.1 x r.1, u.1.2.1.2), u.1.2.2), u.2)
  | .inr (.commit id B κ ν e), u => (shut (boarding C {} (.commit id i (u.1.2.1.1 id) B (κ, ν) e) u.2)).map fun r =>
      (r.1, (u.1.1, (u.1.2.1.1, update u.1.2.1.2 id (some (κ, ν))), u.1.2.2), r.2)
  | .inr (.accept id l x), u => (shut (boarding C {} (.accept id l (u.1.2.1.1 id) x) u.2)).map fun r => (r.1, u.1, r.2)
  | .inr (.prove r c radius _), u => (shut (boarding C {} (.prove r.1 i c radius) u.2)).map fun r =>
      (Option.map (·.1) r.1, (u.1.1, u.1.2.1, Option.map (fun o => .inl o.2) r.1), r.2)
  | .inr (.verify r c), u => ((os r.2.1).bind Sum.getLeft?).elim (.pure (false, u)) fun o =>
      (shut (boarding C { size := fun id => some (u.1.2.1.1 id) } (.verify r c o) u.2)).map fun r => (r.1, u.1, r.2)
  | .inr (.proveKey r c), u => (shut (boarding C {} (.proveKey r.1 i c) u.2)).map fun r => (Option.isSome r.1, (u.1.1, u.1.2.1, Option.map .inr r.1), r.2)
  | .inr (.verifyKey r c), u => ((os r.2.1).bind Sum.getRight?).elim (.pure (false, u)) fun π =>
      (shut (boarding C {} (.verifyKey r c π) u.2)).map fun r => (r.1, u.1, r.2)
  | .inr (.bind ..), u => .pure ((), u)
theorem loose_call (x : Ask₂ Γ) (G : Ghost S) (v : Mid S × Noted Γ × Desk Γ × Board Γ) (u) (ready : Ready C cap i x G)
    (rel : G = (v.1.1, v.1.2.1, v.2.1) ∧ u = (v.1, v.2.2)) :
    Tied (fun r r' => r.1 = r'.1 ∧ ∃ G', Goes C i False x G r.1 G' ∧ G' = (r.2.1.1, r.2.1.2.1, r.2.2.1) ∧ r'.2 = (r.2.1, r.2.2.2))
      (under (boardHost C cap) (using' C i os) x v) (loose C i os x u) := by
  obtain ⟨⟨z, o, π⟩, n, d, b⟩ := v
  obtain ⟨rfl, rfl⟩ := rel
  rcases x with x | x
  · simp only [under, using', loose, lawWith_map, lawWith_sample, PMF.map_comp]
    exact Tied.maps _ fun r hr => ⟨rfl, (r.2, _), ⟨hr, rfl⟩, rfl, rfl⟩
  cases x with
  | bind => simp only [under, using', loose, lawWith_pure, PMF.pure_map]; exact Coupled.pure ⟨trivial, _, rfl, rfl, rfl⟩
  | commit id B κ ν e =>
    simp only [under, using', loose, lawWith_map, board_use (x := .commit id i (o.1 id) B (κ, ν) e) ready, PMF.map_comp]
    exact Tied.maps _ fun r _ => ⟨rfl, _, rfl, rfl, rfl⟩
  | accept id l x =>
    simp only [under, using', loose, lawWith_map, board_use (x := .accept id l (o.1 id) x) ready, PMF.map_comp]
    exact Tied.maps _ fun r _ => ⟨trivial, _, rfl, rfl, rfl⟩
  | prove r c radius =>
    simp only [under, using', loose, lawWith_map, board_use (x := .prove r.1 i c radius) ready, PMF.map_comp]
    exact Tied.maps _ fun r _ => ⟨rfl, _, rfl, rfl, rfl⟩
  | proveKey r c =>
    simp only [under, using', loose, lawWith_map, board_use ready.1, PMF.map_comp]
    exact Tied.maps _ fun r _ => ⟨rfl, _, ⟨False.elim, rfl⟩, rfl, rfl⟩
  | verify r c =>
    simp only [under, using', loose]
    rcases (os r.2.1).bind Sum.getLeft? with _ | y
    · simp only [Option.elim_none, lawWith_pure, PMF.pure_map]; exact Coupled.pure ⟨rfl, _, rfl, rfl, rfl⟩
    · have : boarding C n (.verify r c y) (d, b) = boarding C { size := fun id => some (o.1 id) } (.verify r c y) (d, b) := by
        simp only [boarding, show n.size r.1 = _ from ready.1]
      simp only [Option.elim_some, lawWith_map, board_use (ready.2 y), this, PMF.map_comp]
      exact Tied.maps _ fun r _ => ⟨rfl, _, rfl, rfl, rfl⟩
  | verifyKey r c =>
    simp only [under, using', loose]
    rcases (os r.2.1).bind Sum.getRight? with _ | y
    · simp only [Option.elim_none, lawWith_pure, PMF.pure_map]; exact Coupled.pure ⟨rfl, _, rfl, rfl, rfl⟩
    · simp only [Option.elim_some, lawWith_map, board_use (ready y), PMF.map_comp]
      exact Tied.maps _ fun r _ => ⟨rfl, _, rfl, rfl, rfl⟩

/-! ## The game over the board -/
variable (Qa Qs : ℕ)
abbrev Game₂ (S : Session Γ) := Config (scheme₂ Γ realTest S)
def game₂ (x : Move (scheme₂ Γ realTest S)) (c : Game₂ S) : PMF (x.Reply × Game₂ S) := fixed g ((model₂ Γ realTest S Qa Qs).answer x c)
/-- Session and board, as party `i` calls them. -/
def asked : (x : Ask₂ Γ) → Ideal S → PMF (x.Ans × Ideal S)
  | .inl x, z => (S.own (· ∈ C) i x z.1).map fun r => (r.1, r.2, z.2)
  | .inr x, z => (boardAt C (some i) x z.2).map fun r => (r.1, z.1, r.2)
variable {C} {log : Log (scheme₂ Γ realTest S)} (bad : log.Corrupt = (· ∈ C)) (state : Party Γ.ρ → State₂ Γ) (z : Ideal S)
def IsOracle : Move (scheme₂ Γ realTest S) → Prop | .oracle _ => True | _ => False
theorem law_only {p : OnBoard S α} (h : Only IsOracle p) (c) : lawWith (game₂ g Qa Qs) p c = .pure (Hop.eval (asMoves g S) p, c) :=
  h.law fun x hx => by cases x <;> first | rfl | exact hx.elim
include bad
theorem law_ideal (c x) : lawWith (game₂ g Qa Qs) (move₂ (.ideal c x)) ⟨log, state, z⟩ = if ∀ l ∈ c, l ∈ C then
    (ideal₂ realTest S (· ∈ C) c x z).map fun r => (some r.1, ⟨log, state, r.2⟩) else .pure (none, ⟨log, state, z⟩) := by
  simp only [move₂, lawWith_call, game₂, Model.answer, bad]
  by_cases h : ∀ l ∈ c, l ∈ C
  · simp only [if_pos h, KeyOnly.fixed_map, fixed_sample]
  · simp only [if_neg h]; rfl
theorem law_board (x) : lawWith (game₂ g Qa Qs) (onBoard x) ⟨log, state, z⟩ = (boardAt C none x z.2).map fun r => ((), ⟨log, state, z.1, r.2⟩) := by
  rw [onBoard, lawWith_map, law_ideal g Qa Qs bad, if_pos nofun, PMF.map_comp]
  exact PMF.map_comp ..
theorem law_move (late : S.late = false) (run x) : lawWith (game₂ g Qa Qs) (move₂ (.step i run x)) ⟨log, state, z⟩ =
    if i ∉ C ∧ (model₂ Γ realTest S Qa Qs).allows log i run x ∧ (x.isLeft → ∀ t, ¬ log.Started i run t) then
      (lawWith (asked C i) (stepAt g i run x (state i)) z).map fun r =>
        (some (r.1.1, []), ⟨log.add (.step i run x r.1.1 []), update state i r.1.2, r.2⟩)
    else .pure (none, ⟨log, state, z⟩) := by
  simp only [move₂, lawWith_call, game₂, Model.answer, bad]
  split
  swap; · rfl
  rw [KeyOnly.fixed_bind, fixed_sample]
  refine (PMF.pure_bind ..).trans ?_
  simp only [serve_map, bind_map_left, bind_pure_comp, KeyOnly.fixed_map, Argument.Host.fixed_serve, stepAt, lawWith_via, late]
  refine (PMF.map_comp ..).trans ?_
  congr 2
  · funext r; simp only [Function.comp]; congr!
  · funext y z; rcases y with y | y | y
    · exact (lawWith_call ..).trans rfl
    · exact ((lawWith_call ..).trans (fixed_sample ..)).trans (lawWith_call (asked C i) (.inl y) z).symm
    · exact ((lawWith_call ..).trans (fixed_sample ..)).trans (lawWith_call (asked C i) (.inr y) z).symm
omit bad

/-! ## Logs -/
/-- Two logs on which the caps give one verdict. -/
def Caps (w w' : Log (scheme₂ Γ realTest S)) : Prop := joins₂ w = joins₂ w' ∧ answers₂ w = answers₂ w'
/-- Two inputs that differ in their marks alone. -/
def Like (x x' : In₂ Γ) : Prop :=
  x' = x ∨ (∃ id a b m m', x = .check id a b m ∧ x' = .check id a b m') ∨ ∃ id b ls m m', x = .answer id b ls m ∧ x' = .answer id b ls m'
variable {i Qa Qs} {w w' : Log (scheme₂ Γ realTest S)} {run : ℕ}
theorem Caps.allows (h : Caps w w') {x x'} (e : Like x x') :
    (model₂ Γ realTest S Qa Qs).allows w i run (.inr x) ↔ (model₂ Γ realTest S Qa Qs).allows w' i run (.inr x') := by
  have answer (id b ls m m') : (model₂ Γ realTest S Qa Qs).allows w i run (.inr (.answer id b ls m)) ↔
      (model₂ Γ realTest S Qa Qs).allows w' i run (.inr (.answer id b ls m')) := by
    show #(insert _ (answers₂ w).toFinset) ≤ _ ↔ #(insert _ (answers₂ w').toFinset) ≤ _
    rw [h.2]
  obtain rfl | ⟨id, a, b, m, m', rfl, rfl⟩ | ⟨id, b, ls, m, m', rfl, rfl⟩ := e
  · cases x' <;> first | exact answer .. | rfl | skip
    show (∑ p ∈ insert _ (joins₂ w).toFinset, _ ≤ _ ∧ ∀ p ∈ joins₂ w, _) ↔ (∑ p ∈ insert _ (joins₂ w').toFinset, _ ≤ _ ∧ ∀ p ∈ joins₂ w', _)
    rw [h.1]
  · rfl
  · exact answer ..
theorem Caps.add (h : Caps w w') {x x'} (e : Like x x') (y n) : Caps (w.add (.step i run (.inr x) y n)) (w'.add (.step i run (.inr x') y n)) := by
  have answer (id b ls m m') : Caps (w.add (.step i run (.inr (.answer id b ls m)) y n)) (w'.add (.step i run (.inr (.answer id b ls m')) y n)) := by
    refine ⟨h.1, ?_⟩
    have := h.2
    simp only [answers₂, Log.add, List.filterMap_cons] at this ⊢
    rw [this]; rcases y with y | _ <;> try rfl
    cases y <;> rfl
  obtain rfl | ⟨id, a, b, m, m', rfl, rfl⟩ | ⟨id, b, ls, m, m', rfl, rfl⟩ := e
  · cases x' <;> first | exact answer .. | exact h | exact ⟨congrArg (List.cons _) h.1, h.2⟩
  · exact h
  · exact answer ..
/-- The log of the environment, the log that the reduction keeps, and the log of the game over the board. -/
structure Logs (C : Finset (Party Γ.ρ)) (w₃ : Log (scheme₃ Γ S)) (w w₂ : Log (scheme₂ Γ realTest S)) : Prop where
  pub : w₂.pub = w₃.pub
  corrupt : w₂.Corrupt = (· ∈ C)
  started : ∀ i run t, w₂.Started i run t ↔ w₃.Started i run t
  noted : ∀ i run y, ¬ w₂.Noted i run y ∧ ¬ w₃.Noted i run y
  kept : Caps (plainLog w₃) w
  caps : Caps (plainLog w₃) w₂
variable {w₃ : Log (scheme₃ Γ S)} {w₂ : Log (scheme₂ Γ realTest S)}
theorem Logs.step (h : Logs C w₃ w w₂) {x x'} (e : Like x x') (os y o) : Logs C (w₃.add (.step i run (.inr (x, os)) (y, o) []))
    (w.add (.step i run (.inr x') y [])) (w₂.add (.step i run (.inr x') y [])) := by
  refine ⟨h.pub, ?_, fun l r t => ?_, fun l r t => ?_, h.kept.add e y [], h.caps.add e y []⟩
  · rw [← h.corrupt]; funext l; simp [Log.Corrupt, Log.add]
  · simpa [Log.Started, Log.add] using h.started l r t
  · have := h.noted l r t
    simp only [Log.Noted, Log.add, List.mem_cons, not_exists, not_and] at this ⊢
    exact ⟨fun x o n m => m.elim (fun e => by cases e; simp) (this.1 x o n), fun x o n m => m.elim (fun e => by cases e; simp) (this.2 x o n)⟩
theorem Logs.command (h : Logs C w₃ w w₂) (t y o) : Logs C (w₃.add (.step i run (.inl t) (y, o) [])) w (w₂.add (.step i run (.inl t) y [])) := by
  refine ⟨h.pub, ?_, fun l r t => ?_, fun l r t => ?_, h.kept, h.caps⟩
  · rw [← h.corrupt]; funext l; simp [Log.Corrupt, Log.add]
  · have := h.started l r t
    simp only [Log.Started, Log.add, List.mem_cons, exists_or] at this ⊢
    exact or_congr (by simp) this
  · have := h.noted l r t
    simp only [Log.Noted, Log.add, List.mem_cons, not_exists, not_and] at this ⊢
    exact ⟨fun x o n m => m.elim (fun e => by cases e; simp) (this.1 x o n), fun x o n m => m.elim (fun e => by cases e; simp) (this.2 x o n)⟩
theorem Logs.won {g : Fixed Γ} {f} (h : Logs C w₃ w w₂) (bad : ∀ l, w₃.Corrupt l ↔ l ∈ C)
    (a : Won g (model₃ Γ S Qa Qs) f w₃) : Won g (model₂ Γ realTest S Qa Qs) f w₂ := by
  have agreed {s x y} : (model₂ Γ realTest S Qa Qs).Agreed w₂ s x y = (model₃ Γ S Qa Qs).Agreed w₃ s x y := by
    simp only [Model.Agreed, Model.Enough, Model.Honest, Log.Party, h.started, h.corrupt, bad, h.noted, exists_false, and_false]
  have reach {s x y} (r : (model₂ Γ realTest S Qa Qs).Reach w₂ s x y) : (model₃ Γ S Qa Qs).Reach w₃ s x y := by
    induction r with
    | first => exact .first
    | next _ m ih => exact .next ih (agreed ▸ m)
  refine ⟨⟨a.1.1, .inl ?_, fun x r => ?_⟩, fun x l t => a.2 x ?_ ?_⟩
  · exact h.pub ▸ a.1.2.1.resolve_right fun ⟨_, _, _, _, _, _, _, m⟩ => (h.noted ..).2 m
  · have := a.1.2.2 x (reach r)
    simp only [Model.Fit, Model.Honest, Log.Party, h.corrupt, bad, h.noted, exists_false, and_false] at this ⊢
    exact this
  · cases l with
    | first => exact .first
    | next _ _ _ m => obtain ⟨_, _, _, _, _, m⟩ := m; exact ((h.noted ..).1 m).elim
  · obtain ⟨r, e, c, hc, i, e', run, m⟩ := t
    exact ⟨r, e, c, hc, i, e', run, (h.started ..).1 m⟩

/-! ## The relation between the two worlds -/
abbrev Outer (S : Session Γ) := Log (scheme₂ Γ realTest S) × (Party Γ.ρ → State₂ Γ) × Desk Γ
/-- The simulator holds the trees of each pool that the party has joined. -/
def Faces (d : Desk Γ) (i : Party Γ.ρ) (t : State₂ Γ) : Prop := ∀ id p, t.2 id = some p →
  ∃ m, d.faked (id, i) = some m ∧ m.K = p.order.K ∧ m.listed = (p.own.nodes, p.own.key) ∧ ∀ b < p.own.nodes.length, m.page b ≠ none
def Boarded (C : Finset (Party Γ.ρ)) (cap : ℕ) (k : Public) (f : S.State → Sid → Option (Order Γ)) (v : Play S × Noted Γ × Desk Γ × Board Γ) (u : Outer S × Game₂ S) : Prop :=
  Good C cap f k v.1 v.2.1 ∧ u.1.2.2 = v.2.2.1 ∧ u.2.shared = (v.1.z, v.2.2.2) ∧ u.2.state = v.1.state ∧ Logs C v.1.log u.1.1 u.2.log ∧
    ∀ l ∉ C, Shadow (v.1.state l) (u.1.2.1 l) ∧ Faces v.2.2.1 l (u.1.2.1 l)
/-- One move keeps the relation, unless the run is lost. -/
def BoardMoves (g : Fixed Γ) (S : Session Γ) (C : Finset (Party Γ.ρ)) (Qa Qs : ℕ) (k : Public) (f : S.State → Sid → Option (Order Γ)) : Prop :=
  ∀ (x : Move (scheme₃ Γ S)) v u, Boarded C (Γ.ρ.N * Qa) k f v u → Tied (fun r r' => r.2.1.dead ∨ r.1 = r'.1 ∧ Boarded C (Γ.ρ.N * Qa) k f r.2 r'.2)
    (under (boardHost C (Γ.ρ.N * Qa)) (hosting g C Qa Qs) x v) (under (game₂ g Qa Qs) (extractor C Qa Qs k) x u)

end Glaze.Game.Joined.Arguing
