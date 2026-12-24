import Ml87.Glaze.Moulin.Proof.Engine.RedrawObey
import Ml87.Glaze.MoulinUnaided.Proof.Shared.RedrawDefs
-- A copy of `MoulinUnaided.Proof.Shared.RedrawObey`, cut to what is used here, with no constant changed.
open Moulin.Engine
noncomputable section
namespace MoulinUnaided.Engine.Shared.Redraw
open Classical Finset Moulin.Engine.Redraw
open scoped ENNReal
variable {G : Setup} {F : Face G} {ρ : Rules G} {S : Moulin.Engine.Task G → Crs G} {π : Moulin.Engine.Task G → Trapdoor G} {i : ℕ} {u : Secrets}
theorem code_mode (b : Bool) (c : ℕ) : (mode (F := F) ρ S π i u b).code c = veil u ∨
    (mode (F := F) ρ S π i u b).code c = fun D => D.party := by
  by_cases h : c = i <;> simp [mode, hybrid, Option.filter, h]
theorem opening_mode (b : Bool) (s : Crs G) : (mode (F := F) ρ S π i u b).Opening ρ s :=
  fun c t j x => by
  rcases code_mode (F := F) b c with h | h <;> rw [h]
  exacts [opens_veil x, opens_member _ j x]
theorem once_mode (b : Bool) (s : Crs G) : (mode (F := F) ρ S π i u b).Once ρ s :=
  fun c t j x ht => by
  have e : (if t.to.isSome then 1 else 0) = if t.to.isSome ∧ ([] : Hist G).length ≤ before t then 1 else 0 := by simp
  rw [e]
  rcases code_mode (F := F) b c with h | h <;> rw [h]
  exacts [Obeys.fours (ob_veil (D := scene ρ s t) ht x), Obeys.fours (ob_member (D := scene ρ s t) ht x)]
end MoulinUnaided.Engine.Shared.Redraw
