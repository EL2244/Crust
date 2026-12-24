import Glaze.Game.Quantum.At228.Proof.Argument.Argues.Desk
import Glaze.Game.Proof.Argument.Argues.Hosts
/-! # The two worlds with the board: hosts, logs and the end of a step -/
namespace Glaze.Game.At228.Argument.Host
export Glaze.Game.Argument.Host (Caps Fixed Like Tied blocks filled radius shut shut_map)
end Glaze.Game.At228.Argument.Host
namespace Glaze.Game.At228.Argument.Host.Tied
export Glaze.Game.Argument.Host.Tied (maps)
end Glaze.Game.At228.Argument.Host.Tied
noncomputable section
namespace Glaze.Game.At228.Argument.Host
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
  | .commit id e, u => (shut (boarding C {} (.commit id i (blocks u.1.1 id) (filled e)) u.2)).map fun r => (r.1, u.1, r.2)
  | .accept r, u => (shut (boarding C {} (.accept r (blocks u.1.1 r.1)) u.2)).map fun r => (r.1, u.1, r.2)
  | .prove r c radius, u => (shut (boarding C {} (.prove r.1 i c radius) u.2)).map fun r => (Option.isSome r.1, (u.1.1, r.1), r.2)
  | .verify r c, u => (os r.2.1).elim (.pure (false, u)) fun o =>
      (shut (boarding C { size := fun id => some (blocks u.1.1 id) } (.verify r c o) u.2)).map fun r => (r.1, u.1, r.2)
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
      have : boarding C n (.verify r c y) (d, b) = boarding C { size := fun id => some (blocks z id) } (.verify r c y) (d, b) := by
        simp only [boarding, show n.size r.1 = _ from ready.2.1]
      simp only [Option.elim_some, lawWith_map, board_use (x := .verify r c y) ready.2.2, this, PMF.map_comp]
      exact Tied.maps _ fun r _ => ⟨rfl, _, rfl, rfl, rfl⟩

variable (Qa Qs Qr : ℕ)
variable {C} {log : Log (scheme₂ Γ)} (bad : log.Corrupt = (· ∈ C)) (state : Party Γ.ρ → State₂ Γ) (z : Ideal Γ)
include bad
omit bad

/-! ## Logs -/
variable {i Qa Qs Qr} {w w' : Log (scheme₂ Γ)} {run : ℕ}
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

end Glaze.Game.At228.Argument.Host
