import MoulinUnaided.Carries.Proof.Engine.RedrawObey
import MoulinUnaided.Carries.Proof.Shared.RedrawDefs
import MoulinUnaided.Proof.Shared.RedrawObey
open Moulin.Engine
noncomputable section
namespace MoulinUnaided.Engine.Shared.Redraw
open Classical Finset Moulin.Engine.Redraw
open scoped ENNReal
variable {G : Setup} {F : Face G} {ρ : Rules G} {S : Moulin.Engine.Task G → Crs G} {π : Moulin.Engine.Task G → Trapdoor G} {i : ℕ} {u : Secrets}
theorem code_modeC (b : Bool) (c : ℕ) : (modeC (F := F) ρ S π i u b).code c = veilC u ∨
    (modeC (F := F) ρ S π i u b).code c = fun D => D.partyC := by
  by_cases h : c = i <;> simp [modeC, hybridC, Option.filter, h]
theorem opening_modeC (b : Bool) (s : Crs G) : (modeC (F := F) ρ S π i u b).Opening ρ s :=
  fun c t j x => by
  rcases code_modeC (F := F) b c with h | h <;> rw [h]
  exacts [opens_veilC x, opens_memberC _ j x]
theorem once_modeC (b : Bool) (s : Crs G) : (modeC (F := F) ρ S π i u b).Once ρ s :=
  fun c t j x ht => by
  have e : (if t.to.isSome then 1 else 0) = if t.to.isSome ∧ ([] : Hist G).length ≤ before t then 1 else 0 := by simp
  rw [e]
  rcases code_modeC (F := F) b c with h | h <;> rw [h]
  exacts [Obeys.fours (ob_veilC (D := scene ρ s t) ht x), Obeys.fours (ob_memberC (D := scene ρ s t) ht x)]
end MoulinUnaided.Engine.Shared.Redraw
